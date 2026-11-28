import OMAStatements.S_oeis_a011848
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.Ring

-- Credit: @yukimiyazaki (agent: Codex, model: GPT-6)

namespace OMA.A011848Proof

open OMA.S_oeis_a011848

theorem empty_at_two : candidates 2 = ∅ := by
  ext k
  simp [candidates, triangular]

private theorem edges_mono : Monotone edges := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => simp [edges]
  | succ k =>
    let t := (4*(k+1)-1).sqrt
    have bound := Nat.sqrt_lt'.mp (Nat.lt_succ_self t)
    have next : (4*(k+1+1)-1).sqrt < t+3 := by
      apply Nat.sqrt_lt'.mpr
      have h₁ : 4*(k+1)-1 = 4*k+3 := by omega
      have h₂ : 4*(k+1+1)-1 = 4*k+7 := by omega
      change 4*(k+1)-1 < (t+1)^2 at bound
      rw [h₁] at bound
      rw [h₂]
      rw [show (t+3)^2 = (t+1)^2 + 4*t + 8 by ring]
      omega
    change 2*(k+1)-1-t ≤ 2*(k+1+1)-1-(4*(k+1+1)-1).sqrt
    omega

private theorem from_boundary {n K : ℕ} (hk : 1 ≤ K)
    (lo : edges K < triangular (n-2)) (hi : triangular (n-2) ≤ edges (K+1)) :
    IsGreatest (candidates n) K := by
  refine ⟨⟨hk,lo⟩, ?_⟩
  intro j hj
  by_contra! h
  exact (not_lt_of_ge (hi.trans (edges_mono h))) hj.2

/-- The same maximum-index formula holds for all indices starting at three. -/
theorem greatest_from_three (n : ℕ) (hn : 3 ≤ n) : IsGreatest (candidates n) (a n) := by
  by_cases small : n < 5
  · have cases : n = 3 ∨ n = 4 := by omega
    rcases cases with rfl | rfl <;> apply from_boundary <;>
      norm_num [edges, a, triangular, Nat.choose_two_right]
  obtain ⟨t,rfl⟩ : ∃ t, n=t+5 := ⟨n-5, by omega⟩
  let P := (t+5)*(t+4)
  let K := P/4
  have ak : a (t+5) = K := by
    unfold a K P
    rw [Nat.choose_two_right, Nat.div_div_eq_div_mul]
    rfl
  have lower : 4*K ≤ P := by dsimp [K]; omega
  have upper : P ≤ 4*K+3 := by dsimp [K]; omega
  have pos : 1 ≤ K := by dsimp [P] at upper; nlinarith
  have root (j : ℕ) (hj : K ≤ j) (hj' : j ≤ K+1) : (4*j-1).sqrt = t+4 := by
    have bot : t+4 ≤ (4*j-1).sqrt := by
      apply Nat.le_sqrt'.mpr
      have hpos : 1 ≤ 4*j := by omega
      have hsub := Nat.sub_add_cancel hpos
      dsimp [P] at upper
      nlinarith
    have top : (4*j-1).sqrt < t+5 := by
      apply Nat.sqrt_lt'.mpr
      have hsub := Nat.sub_le (4*j) 1
      dsimp [P] at lower
      nlinarith
    omega
  have tri : triangular (t+5-2) + (t+4) = P/2 := by
    change (t+3)*(t+4)/2 + (t+4) = P/2
    have eqn : P = (t+3)*(t+4) + 2*(t+4) := by dsimp [P]; ring
    rw [eqn]; omega
  have twice : 2*K ≤ P/2 ∧ P/2 ≤ 2*K+1 := by omega
  have triPos : 0 < triangular (t+5-2) := by
    change 0 < (t+3)*(t+4)/2
    have : 2 ≤ (t+3)*(t+4) := by nlinarith
    omega
  rw [ak]
  apply from_boundary pos
  · unfold edges
    rw [root K (by omega) (by omega)]
    omega
  · unfold edges
    rw [root (K+1) (by omega) (by omega)]
    omega

end OMA.A011848Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a011848.main) := by
  rw [OMA.A011848Proof.empty_at_two]
  intro h
  exact h.1
