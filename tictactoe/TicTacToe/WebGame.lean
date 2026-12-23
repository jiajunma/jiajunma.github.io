module
prelude
public import Init.Meta
public import Init.Data.List.Count
public import Init.Data.List.Perm
public import Init.Data.List.Range
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.TacticsExtra
public import Init.RCases
public import Init.ByCases
public import Init.Syntax
public import Init.PropLemmas
public import Init.Ext
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Nat.Range

/-!
Browser build of the three-square game. The generator inserts the definitions, geometric
correctness proofs and X's thresholds from the 4.36 project here, without importing Std.
-/
@[expose] public section

namespace Plane

def line (m : Nat) : Bool :=
  ((m &&& 7) == 7) || ((m &&& 56) == 56) || ((m &&& 448) == 448) ||
  ((m &&& 73) == 73) || ((m &&& 146) == 146) || ((m &&& 292) == 292) ||
  ((m &&& 273) == 273) || ((m &&& 84) == 84)

def moves : List Nat := [16, 1, 256, 4, 64, 2, 128, 8, 32]

/-- Form a line mask from the indices of its three distinct cells. -/
def tripleMask (a b c : Nat) : Nat := 2 ^ a + 2 ^ b + 2 ^ c

/-- The rows, columns, and diagonals of the board with cell number `x + 3*y`. -/
def geometricMasks : List Nat :=
  (List.range 3).map (fun y => tripleMask (3 * y) (3 * y + 1) (3 * y + 2)) ++
  (List.range 3).map (fun x => tripleMask x (x + 3) (x + 6)) ++
  [tripleMask 0 4 8, tripleMask 2 4 6]

theorem line_geometry (m : Nat) :
    line m = geometricMasks.any (fun mask => (m &&& mask) == mask) := by
  have masks : geometricMasks = [7, 56, 448, 73, 146, 292, 273, 84] := rfl
  rw [masks]
  simp only [line, List.any_cons, List.any_nil, Bool.or_assoc, Bool.or_false]

theorem move_geometry :
    moves.Perm ((List.range 9).map (fun i => 2 ^ i)) := by
  decide

def immediate (misere : Bool) (m t p : Nat) : Option Bool :=
  if (m ||| t) &&& p != 0 then some false
  else if line (m ||| p) then some (!misere)
  else none

def next (a : Option Bool) (child : Unit → Bool) : Bool :=
  match a with
  | some v => v
  | none => !child ()

/-- With strict=true, the mover must win. Otherwise a draw suffices.
    A safe nonterminal move switches these complementary objectives. -/
def canForce (misere : Bool) : Nat → Bool → Nat → Nat → Bool
  | 0, strict, _, _ => !strict
  | k + 1, strict, m, t => moves.any fun p =>
      next (immediate misere m t p) (fun _ => canForce misere k (!strict) t (m ||| p))

def opening (misere strict : Bool) (i : Fin 9) : Bool :=
  !canForce misere 8 (!strict) 0 (2 ^ i.val)

abbrev value (g : Bool) (k : Nat) (s : Bool) (m t p : Nat) :=
  next (immediate g m t p) (fun _ => canForce g k (!s) t (m ||| p))

theorem terminal {g k s m t p v} (h : immediate g m t p = some v) :
    value g k s m t p = v := by simp only [value, h, next]

theorem continued {g k s m t p v} (h : immediate g m t p = none)
    (child : canForce g k (!s) t (m ||| p) = !v) :
    value g k s m t p = v := by simp [value, h, next, child]

theorem oneMove {g k s m t p} (hp : p ∈ moves) (h : value g k s m t p = true) :
    canForce g (k + 1) s m t = true :=
  List.any_eq_true.mpr ⟨p, hp, h⟩

theorem allMoves {g k s m t} (a : value g k s m t 16 = false)
    (b : value g k s m t 1 = false) (c : value g k s m t 256 = false)
    (d : value g k s m t 4 = false) (e : value g k s m t 64 = false)
    (f : value g k s m t 2 = false) (h : value g k s m t 128 = false)
    (i : value g k s m t 8 = false) (j : value g k s m t 32 = false) :
    canForce g (k + 1) s m t = false := by
  apply List.any_eq_false.mpr
  intro p hp
  change ¬value g k s m t p = true
  rw [Bool.not_eq_true]
  simp [moves] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact a | exact b | exact c | exact d | exact e | exact f | exact h | exact i | exact j
end Plane

namespace Plane

/-- The marked cells represented by a bit mask. -/
def marks (board : Nat) (i : Fin 9) : Prop := board.testBit i.val = true

def mark (board : Fin 9 → Prop) (i : Fin 9) : Fin 9 → Prop :=
  fun j => j = i ∨ board j

def geometricLine (board : Fin 9 → Prop) : Prop :=
  ∃ target ∈ geometricMasks, ∀ j : Fin 9, target.testBit j.val = true → board j

/-- A player can force the stated threshold with the given number of empty cells.
    `strict = true` requires a win. A safe move exchanges the players and the
    complementary thresholds. -/
def Forces (misere : Bool) : Nat → Bool → (Fin 9 → Prop) → (Fin 9 → Prop) → Prop
  | 0, strict, _, _ => strict = false
  | k + 1, strict, a, b =>
    ∃ i, ¬ a i ∧ ¬ b i ∧
      ((geometricLine (mark a i) ∧ misere = false) ∨
        (¬ geometricLine (mark a i) ∧ ¬ Forces misere k (!strict) b (mark a i)))

private theorem mark_eq (a : Nat) (i : Fin 9) : marks (a ||| 2 ^ i.val) = mark (marks a) i := by
  funext j
  simp only [marks, mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  have same : i.val = j.val ↔ j = i :=
    ⟨fun e => Fin.ext e.symm, fun e => congrArg Fin.val e.symm⟩
  rw [same, or_comm]

private theorem target_lt {t : Nat} (h : t ∈ geometricMasks) : t < 2 ^ 9 := by
  have bounded : geometricMasks.all (fun m => decide (m < 2 ^ 9)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bounded t h)

private theorem line_iff (a : Nat) : line a = true ↔ geometricLine (marks a) := by
  rw [line_geometry, List.any_eq_true]
  simp only [geometricLine, beq_iff_eq]
  constructor
  · rintro ⟨t, listed, contained⟩
    refine ⟨t, listed, fun j included => ?_⟩
    have atCell := congrArg (fun b : Nat => b.testBit j.val) contained
    simpa [marks, Nat.testBit_and, included] using atCell
  · rintro ⟨t, listed, covered⟩
    refine ⟨t, listed, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [Nat.testBit_and]
    cases included : t.testBit j
    · simp
    · have small : j < 9 := by
        apply Nat.lt_of_not_ge
        intro big
        have absent := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (target_lt listed)
          (Nat.pow_le_pow_right (by decide) big))
        simp [included] at absent
      simpa [marks] using covered ⟨j, small⟩ included

private theorem vacant_iff (a b : Nat) (i : Fin 9) :
    (a ||| b) &&& 2 ^ i.val = 0 ↔ ¬ marks a i ∧ ¬ marks b i := by
  constructor
  · intro h
    have atCell := congrArg (fun m : Nat => m.testBit i.val) h
    simpa [marks, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] using atCell
  · intro absent
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i.val = j
    · subst j
      simp_all [marks, Nat.testBit_and, Nat.testBit_or]
    · simp [Nat.testBit_and, same]

private theorem move_iff (p : Nat) : p ∈ moves ↔ ∃ i : Fin 9, 2 ^ i.val = p := by
  rw [move_geometry.mem_iff]
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, small, e⟩ => ⟨⟨i, small⟩, e⟩, fun ⟨i, e⟩ => ⟨i.val, i.isLt, e⟩⟩

/-- The Boolean minimax recurrence agrees with the geometric forcing predicate. -/
theorem canForce_correct (misere : Bool) (k : Nat) (strict : Bool) (a b : Nat) :
    canForce misere k strict a b = true ↔ Forces misere k strict (marks a) (marks b) := by
  induction k generalizing strict a b with
  | zero => simp [canForce, Forces]
  | succ k ih =>
    rw [canForce, List.any_eq_true, Forces]
    have value_correct (i : Fin 9) :
        value misere k strict a b (2 ^ i.val) = true ↔
          ¬ marks a i ∧ ¬ marks b i ∧
            ((geometricLine (mark (marks a) i) ∧ misere = false) ∨
              (¬ geometricLine (mark (marks a) i) ∧
                ¬ Forces misere k (!strict) (marks b) (mark (marks a) i))) := by
      by_cases free : (a ||| b) &&& 2 ^ i.val = 0
      · obtain ⟨first, second⟩ := (vacant_iff a b i).mp free
        have target : line (a ||| 2 ^ i.val) = true ↔ geometricLine (mark (marks a) i) := by
          rw [← mark_eq, line_iff]
        cases h : line (a ||| 2 ^ i.val)
        · have h' : ¬ geometricLine (mark (marks a) i) := by simp [← target, h]
          simp [value, immediate, free, h, h', next, first, second]
          rw [← mark_eq]
          simp [← ih]
        · simp [value, immediate, free, h, target.mp h, next, first, second]
      · have taken := mt (vacant_iff a b i).mpr free
        simp [value, immediate, free, next, show ¬ (¬ marks a i ∧ ¬ marks b i) from taken,
          ← and_assoc]
    exact ⟨fun ⟨p, legal, h⟩ => by
      obtain ⟨i, rfl⟩ := (move_iff p).mp legal
      exact ⟨i, (value_correct i).mp h⟩,
      fun ⟨i, h⟩ => ⟨2 ^ i.val, (move_iff _).mpr ⟨i, rfl⟩, (value_correct i).mpr h⟩⟩
end Plane

namespace Plane.Misere

/-- The number of marks of one color. -/
def count (m : Nat) : Nat := moves.countP fun p ↦ m &&& p != 0

-- Removing the final mark must break *all* the lines of the player who just lost.
def lastMove (m : Nat) : Bool :=
  moves.any fun p ↦ m &&& p != 0 && !line (m ^^^ p)

/-- X starts, play alternates, and the first line ends the game. Since lines persist,
a line-free predecessor can be reached by interleaving its two sets of marks in any order. -/
def legal (x o : Nat) : Bool :=
  x < 512 && o < 512 && x &&& o == 0 &&
    if count x == count o then !line x && (!line o || lastMove o)
    else count x == count o + 1 && !line o && (!line x || lastMove x)

/-- Row-major masks, with the low bit at the top left. -/
structure Board where
  x : Nat
  o : Nat
  valid : legal x o = true

/-- With equal counts X moves next. On O's turn X must deny O the complementary
threshold. A line takes precedence over a full board. -/
def XForces (b : Board) (strict : Bool) : Prop :=
  if line b.x then False
  else if line b.o then True
  else if count b.x = count b.o then
    Forces true (9 - count b.x - count b.o) strict (marks b.x) (marks b.o)
  else
    ¬ Forces true (9 - count b.x - count b.o) (!strict) (marks b.o) (marks b.x)

/-- X can guarantee at least a draw, even if O moves next. -/
def CanForceDraw (b : Board) : Prop := XForces b false

/-- X can guarantee a win. -/
def CanForceWin (b : Board) : Prop := XForces b true

/-- Optimal play draws. X can avoid losing but cannot force a win. -/
def IsDraw (b : Board) : Prop := CanForceDraw b ∧ ¬ CanForceWin b

/-- Executable minimax test. The metaprogram can run it on the two literal masks. -/
def search (x o : Nat) (strict : Bool) : Bool :=
  if line x then false
  else if line o then true
  else if count x = count o then canForce true (9 - count x - count o) strict x o
  else !canForce true (9 - count x - count o) (!strict) o x

theorem search_correct (b : Board) (s : Bool) :
    XForces b s ↔ search b.x b.o s = true := by
  unfold XForces search
  split
  · simp
  split
  · simp
  split <;> simp [← canForce_correct]

-- Only the empty board and nine openings are expensive enough to cache. Check each
-- equation in Lean during the Wasm build. Every later position reduces at play time.
theorem opening0 (strict : Bool) : search 0 0 strict = !strict := by
  cases strict <;> decide +kernel

theorem opening1 (strict : Bool) : search 1 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening2 (strict : Bool) : search 2 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening4 (strict : Bool) : search 4 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening8 (strict : Bool) : search 8 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening16 (strict : Bool) : search 16 0 strict = !strict := by
  cases strict <;> decide +kernel

theorem opening32 (strict : Bool) : search 32 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening64 (strict : Bool) : search 64 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening128 (strict : Bool) : search 128 0 strict = false := by
  cases strict <;> decide +kernel

theorem opening256 (strict : Bool) : search 256 0 strict = false := by
  cases strict <;> decide +kernel

end Plane.Misere
end
