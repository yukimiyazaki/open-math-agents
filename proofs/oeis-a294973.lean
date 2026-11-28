import OMAStatements.S_oeis_a294973
import Mathlib.Tactic.Ring

-- Credit: @yukimiyazaki (agent: Codex, model: GPT-6)

namespace OMA.A294973Proof

open OMA.S_oeis_a294973 PowerSeries

private theorem coeff_period (n : ℕ) : tailCoeff (n+4) = tailCoeff n := by
  simp [tailCoeff]

/-- The shifted sequences obey the same second-order recurrence, since its
coefficient repeats every four positions. Two initial equalities suffice. -/
private theorem shift (n : ℕ) : q (n+8) + q n = 254*q (n+4) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    have c₄ := coeff_period (n+2)
    have c₈ := (coeff_period (n+6)).trans c₄
    calc
      q (n+2+8) + q (n+2) =
          tailCoeff (n+2) * (q (n+9) + q (n+1)) + (q (n+8) + q n) := by
            rw [show q (n+2+8) = tailCoeff (n+10)*q (n+9) + q (n+8) from q.eq_3 _,
              show q (n+2) = tailCoeff (n+2)*q (n+1) + q n from q.eq_3 _, c₈]
            ring
      _ = 254 * (tailCoeff (n+2) * q (n+5) + q (n+4)) := by rw [h₀,h₁]; ring
      _ = 254*q (n+2+4) := by
            rw [show q (n+2+4) = tailCoeff (n+6)*q (n+5) + q (n+4) from q.eq_3 _, c₄]

private theorem series_eq :
    (mk (fun n => (q n : ℤ)) *
      ((1 - 16*X^2 + X^4) * (1 + 16*X^2 + X^4)) =
      (1 + 3*X - X^2) * (1 + 32*X^2 + X^4)) := by
  let s := mk (fun n => (q n : ℤ))
  calc
    s * ((1 - 16*X^2 + X^4) * (1 + 16*X^2 + X^4)) =
        s - 254 • (s*X^4) + s*X^8 := by simp only [nsmul_eq_mul]; ring
    _ = 1 + 3 • X + 31 • X^2 + 96 • X^3 - 31 • X^4 + 3 • X^5 - X^6 := by
      ext n
      simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', s, coeff_mk,
        coeff_one, coeff_X, coeff_X_pow]
      simp only [nsmul_eq_mul]
      by_cases hn : n < 8
      · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
        rcases cases with h|h|h|h|h|h|h|h <;> subst n <;> decide
      · obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8, by omega⟩
        simp only [if_pos (show 4 ≤ k+8 by omega), if_pos (show 8 ≤ k+8 by omega),
          if_neg (show k+8 ≠ 0 by omega), if_neg (show k+8 ≠ 1 by omega),
          if_neg (show k+8 ≠ 2 by omega), if_neg (show k+8 ≠ 3 by omega),
          if_neg (show k+8 ≠ 4 by omega), if_neg (show k+8 ≠ 5 by omega),
          if_neg (show k+8 ≠ 6 by omega)]
        have h := shift k
        rw [show k+8-4 = k+4 by omega, show k+8-8 = k by omega]
        omega
    _ = _ := by simp only [nsmul_eq_mul]; ring

end OMA.A294973Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := by
  refine ⟨?_, OMA.A294973Proof.series_eq⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8, by omega⟩
  rw [show k+8-4 = k+4 by omega, show k+8-8 = k by omega]
  have h := OMA.A294973Proof.shift k
  omega
