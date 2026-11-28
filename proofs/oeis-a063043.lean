import OMAStatements.S_oeis_a063043
import Mathlib.Tactic.NormNum.Prime

-- Credit: @yukimiyazaki (agent: Codex, model: GPT-6)

namespace OMA.A063043Proof

open OMA.S_oeis_a063043

/-- Successive values from 17, up to and including its first repeated term. -/
private def tail17 : List ℕ :=
  [222, 111, 37, 1148, 574, 287, 41, 1518, 759, 253, 23, 438, 219, 73,
   5184, 2592, 1296, 648, 324, 162, 81, 27, 9, 3, 7, 36, 18, 9]

/-- The different cycle recorded in A063044 closes after fifteen steps. -/
private def tail29 : List ℕ :=
  [668, 334, 167, 27222, 13611, 4537, 349, 121104, 60552, 30276, 15138,
   7569, 2523, 841, 29]

/-- Check each adjacent pair in a proposed orbit. -/
private def followsTrail (start : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => step start = x ∧ followsTrail x xs

private theorem knownTrails :
    followsTrail 17 tail17 ∧ followsTrail 29 tail29 ∧ followsTrail 3 [7, 36, 18, 9, 3] := by
  simp only [tail17, tail29, followsTrail]
  repeat' apply And.intro
  all_goals first | exact True.intro | (norm_num [step] <;> repeat' (rw [primeAtMost]; norm_num))

private theorem shift (start k : ℕ) : orbit start (k+1) = orbit (step start) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

private theorem orbit_of_trail (start : ℕ) (xs : List ℕ) (h : followsTrail start xs)
    (i : ℕ) (hi : i ≤ xs.length) : orbit start i = (start :: xs)[i]?.getD 0 := by
  induction xs generalizing start i with
  | nil =>
    have hz : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [shift, h.1]
      exact ih x h.2 i (Nat.le_of_succ_le_succ hi)

private theorem check17 (i : ℕ) (hi : i ≤ 28) :
    orbit 17 i = (17 :: tail17)[i]?.getD 0 :=
  orbit_of_trail 17 tail17 knownTrails.1 i hi

private theorem return29 : orbit 29 15 = 29 :=
  orbit_of_trail 29 tail29 knownTrails.2.1 15 (by decide)

private theorem check3 (i : ℕ) (hi : i ≤ 5) :
    orbit 3 i = (cycleOfThree ++ [3])[i]?.getD 0 :=
  orbit_of_trail 3 [7, 36, 18, 9, 3] knownTrails.2.2 i hi

end OMA.A063043Proof

open OMA.S_oeis_a063043 OMA.A063043Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a063043.main := by
  refine ⟨⟨check17 23 (by decide), check17 28 (by decide)⟩, ?_, ?_, ?_⟩
  · intro i j
    rw [check17 i (by omega), check17 j (by omega)]
    have distinct : ∀ i j : Fin 28,
        (17 :: tail17)[i.val]?.getD 0 = (17 :: tail17)[j.val]?.getD 0 ↔ i = j := by decide
    exact distinct i j
  · refine ⟨?_, check3 5 (by decide)⟩
    change [orbit 3 0, orbit 3 1, orbit 3 2, orbit 3 3, orbit 3 4] = cycleOfThree
    rw [check3 0 (by decide), check3 1 (by decide), check3 2 (by decide),
      check3 3 (by decide), check3 4 (by decide)]
    rfl
  · intro uniqueCycle
    have member := uniqueCycle 29 (by decide) ⟨15, by decide, return29⟩
    exact (by decide : 29 ∉ cycleOfThree) member
