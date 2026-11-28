import OMAStatements.S_oeis_a127363
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Credit: @yukimiyazaki (agent: Codex, model: GPT-6)
namespace OMA.A127363Proof

open OMA.S_oeis_a127363 Finset

private def entry (n k : ℕ) : ℤ := n.choose (k/2)

private def row (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | k+1 => -4*row n k + entry n (k+1)

/-- Horner evaluation of the initial segment of a doubled binomial row. -/
private lemma row_sum (n k : ℕ) :
    row n k = ∑ j ∈ range (k+1), entry n j * (-4 : ℤ)^(k-j) := by
  induction k with
  | zero => simp [row,entry]
  | succ k ih =>
    rw [row, ih, mul_sum]
    conv_rhs => rw [sum_range_succ]
    have step : (∑ j ∈ range (k+1), -4 * (entry n j * (-4 : ℤ)^(k-j))) =
        ∑ j ∈ range (k+1), entry n j * (-4 : ℤ)^(k+1-j) := by
      apply sum_congr rfl
      intro j hj
      rw [show k+1-j = k-j+1 by have := mem_range.mp hj; omega, pow_succ]
      ring
    rw [step]
    simp

private lemma diagonal (n : ℕ) : row n n = a n := row_sum n n

private lemma pascal (n k : ℕ) :
    entry (n+1) (k+2) = entry n (k+2) + entry n k := by
  unfold entry
  rw [show (k+2)/2 = k/2+1 by omega, Nat.choose_succ_succ]
  push_cast
  ring

private lemma next_row (n k : ℕ) :
    row (n+1) (k+2) = row n (k+2) + row n k := by
  induction k with
  | zero =>
    simp [row,entry,Nat.choose_one_right]
    ring
  | succ k ih =>
    calc
      row (n+1) (k+1+2) = -4*row (n+1) (k+2) + entry (n+1) (k+3) := rfl
      _ = (-4*row n (k+2) + entry n (k+3)) + (-4*row n k + entry n (k+1)) := by
        rw [ih, pascal n (k+1)]
        ring
      _ = row n (k+1+2) + row n (k+1) := rfl

private def middle (n : ℕ) : ℤ := entry n n

private lemma two_middle (n : ℕ) : entry n (n+1) = middle n := by
  unfold middle entry
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [show (n+1)/2 = n/2 by omega]
  · rw [show (n+1)/2 = m+1 by omega, show n/2 = m by omega, hm, Nat.choose_symm_half]

/-- Evaluating Pascal's rule leaves only the middle coefficient on the boundary. -/
private lemma first_order (n : ℕ) : 4*a (n+1) + 17*a n = 5*middle n := by
  cases n with
  | zero => decide
  | succ k =>
    let n := k+1
    have h := next_row n k
    have h₁ : row n (n+1) = -4*row n n + middle n := by rw [row, two_middle]
    have h₂ : row n n = -4*row n k + middle n := rfl
    change row (n+1) (n+1) = row n (n+1) + row n k at h
    rw [h₁] at h
    change 4*a (n+1) + 17*a n = 5*middle n
    rw [← diagonal, ← diagonal]
    linarith

private lemma middle_step (m : ℕ) :
    ((m : ℤ)+1)*middle (2*m+1) = (2*(m : ℤ)+1)*middle (2*m) ∧
    middle (2*m+2) = 2*middle (2*m+1) := by
  unfold middle entry
  rw [show (2*m+1)/2 = m by omega, show 2*m/2 = m by omega,
    show (2*m+2)/2 = m+1 by omega]
  have h := Nat.succ_mul_choose_eq (2*m) m
  rw [Nat.choose_symm_half] at h
  constructor
  · exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
        (m+1)*(2*m+1).choose m = (2*m+1)*(2*m).choose m)
  · rw [Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast
    ring

private lemma middle_rec (n : ℕ) : ((n : ℤ)+3)*middle (n+2) =
    2*middle (n+1) + 4*((n : ℤ)+1)*middle n := by
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [show n = 2*m by omega]
    obtain ⟨h,dbl⟩ := middle_step m
    rw [dbl]
    push_cast
    linarith
  · rw [hm]
    obtain ⟨_,dbl⟩ := middle_step m
    obtain ⟨h,_⟩ := middle_step (m+1)
    rw [show 2*(m+1) = 2*m+2 by omega, dbl] at h
    rw [dbl]
    push_cast at *
    linarith

end OMA.A127363Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127363.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
  simp only [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega,
    show k+3-3 = k by omega]
  have h₀ := OMA.A127363Proof.first_order k
  have h₁ := OMA.A127363Proof.first_order (k+1)
  have h₂ := OMA.A127363Proof.first_order (k+2)
  have h := OMA.A127363Proof.middle_rec k
  have lift₂ := congrArg (fun x : ℤ => ((k : ℤ)+3)*x) h₂
  have lift₀ := congrArg (fun x : ℤ => (4*((k : ℤ)+1))*x) h₀
  dsimp at lift₂ lift₀
  push_cast
  linarith
