module
prelude
public meta import Init.Data.Stream
public meta import Init.Data.ToString.Macro
public meta import Init.Data.ToString.Basic
public meta import Init.Data.String.Basic
public import TicTacToe.WebGame
public meta import TicTacToe.WebGame

public meta section
namespace Plane.Misere
open Lean

declare_syntax_cat tttCell
syntax "." : tttCell
syntax ident : tttCell

declare_syntax_cat tttRow
syntax tttCell ppHardSpace tttCell ppHardSpace tttCell : tttRow

private def parseRows (a b c : TSyntax `tttRow) : MacroM (Nat × Nat) := do
  let cells := #[a, b, c].flatMap fun row => row.raw.getArgs
  let mut x := 0
  let mut o := 0
  for cell in cells, i in List.range 9 do
    match (⟨cell⟩ : TSyntax `tttCell) with
    | `(tttCell| .) => pure ()
    | `(tttCell| $id:ident) =>
      match id.getId.eraseMacroScopes with
      | `X => x := x ||| 2 ^ i
      | `O => o := o ||| 2 ^ i
      | _ => Macro.throwErrorAt id "expected X, O or ."
    | _ => Macro.throwUnsupported
  unless legal x o do
    if count x != count o && count x != count o + 1 then
      Macro.throwError s!"X starts and players alternate. Found {count x} X and {count o} O."
    Macro.throwError "play must stop as soon as a player makes a line"
  return (x, o)

/-- Nine cells in reading order. X starts, O replies, and a dot is empty. -/
macro:max "[board|" ppLine a:tttRow ppLine b:tttRow ppLine c:tttRow ppDedent(ppLine) "]" :
    term => do
  let (x, o) ← parseRows a b c
  `(Board.mk $(quote x) $(quote o) (by decide))

-- Restore the diagram in goals, error messages and generated code.
@[app_unexpander Board.mk]
def unexpandBoard : PrettyPrinter.Unexpander
  | `($_ $x:num $o:num $_) => do
    let cell (i : Nat) : PrettyPrinter.UnexpandM (TSyntax `tttCell) := do
      if x.getNat.testBit i then `(tttCell| $(mkIdent `X):ident)
      else if o.getNat.testBit i then `(tttCell| $(mkIdent `O):ident)
      else `(tttCell| .)
    let row (i : Nat) : PrettyPrinter.UnexpandM (TSyntax `tttRow) := do
      `(tttRow| $(← cell i):tttCell $(← cell (i+1)):tttCell $(← cell (i+2)):tttCell)
    `([board| $(← row 0) $(← row 3) $(← row 6)])
  | _ => throw ()

/-- Prove a concrete claim by reducing it to the verified minimax recurrence. -/
macro "solve_tictactoe" : tactic =>
  `(tactic| (simp only [IsDraw, CanForceDraw, CanForceWin, search_correct,
      opening0, opening1, opening2, opening4, opening8, opening16, opening32, opening64,
      opening128, opening256] <;> decide +kernel))

/-- Search chooses the proposition. Only a checked theorem can produce the required
axiom report. Each browser request runs in a fresh Lean environment. -/
macro "#tictactoe " b:term : command => do
  let `([board| $a:tttRow $r:tttRow $c:tttRow]) := b
    | Macro.throwErrorAt b "expected a board diagram"
  let (x, o) ← parseRows a r c
  let (name, claim) ←
    if !search x o false then pure ("oWins", ← `(¬ CanForceDraw $b))
    else if search x o true then pure ("xWins", ← `(CanForceWin $b))
    else pure ("draw", ← `(IsDraw $b))
  -- Separate repeated queries, including two diagrams with the same outcome.
  let pos := (b.raw.getPos?.getD 0).byteIdx
  let id := mkIdent (Name.str (Name.mkSimple s!"query{pos}") name)
  let proof ← `(command| theorem $id : $claim := by solve_tictactoe)
  let audit ← `(command| #print axioms $id)
  return ⟨mkNullNode #[proof.raw, audit.raw]⟩

/-- Send the checked masks to the web Infoview, which renders the interactive board. -/
macro "#play_tictactoe" b:(term)? : command => do
  let start ← match b with
    | some t => pure t
    | none => `([board| . . .  . . .  . . .])
  `(command| #eval ("#play_tictactoe", Board.x $start, Board.o $start))

end Plane.Misere
end
