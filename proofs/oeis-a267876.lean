import OMAStatements.S_oeis_a267876

/-!
# OEIS A267876: the intended conjecture, with the recurrence for n ≥ 6

The statement file on this branch changes one thing: the range of the recurrence (5 < n instead
of 3 < n). As printed in the entry the recurrence fails at n = 5; see issue 222789.
This file proves the corrected statement in full.
-/

namespace OMA.A267876Proof

open OMA.S_oeis_a267876 PowerSeries

/-- Right of the light cone every cell is ON from row 1 on. -/
lemma state_right (t : ℕ) : ∀ i : ℤ, (t : ℤ) + 1 < i → state (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    rw [state]
    simp only [state]
    have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    rw [h1, h2, h3]; decide
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [state, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

/-- Left of the light cone every cell is ON from row 1 on. -/
lemma state_left (t : ℕ) : ∀ i : ℤ, i < -((t : ℤ) + 1) → state (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    rw [state]
    simp only [state]
    have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    rw [h1, h2, h3]; decide
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [state, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

lemma state_four (i : ℤ) : state 4 i = true := by
  rcases (by omega : i < -4 ∨ (-4 ≤ i ∧ i ≤ 4) ∨ 4 < i) with h | ⟨h1, h2⟩ | h
  · exact state_left 3 i (by norm_num; omega)
  · interval_cases i <;> decide +kernel
  · exact state_right 3 i (by norm_num; omega)

/-- From row 4 on, every cell is ON. -/
lemma state_ge_four (k : ℕ) : ∀ i : ℤ, state (k + 4) i = true := by
  induction k with
  | zero => simpa using state_four
  | succ k ih =>
    intro i
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, state, ih, ih, ih]
    decide

/-- For n ≥ 4 the row reads as 2n+1 digits 1 in base 10. -/
lemma a_all (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) * (10 - 1) = 10 ^ (2 * n + 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hs : a (k + 4) = ∑ j ∈ Finset.range (2 * (k + 4) + 1), 10 ^ j := by
    simp only [a]
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_range_reflect (fun j => 10 ^ j) _)
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_pos (state_ge_four k _)]
    show 10 ^ (2 * (k + 4) - x) = 10 ^ (2 * (k + 4) + 1 - 1 - x)
    rw [show 2 * (k + 4) + 1 - 1 - x = 2 * (k + 4) - x by omega]
  rw [hs]
  push_cast
  exact geom_sum_mul _ _

lemma a_zero : a 0 = 1 := by decide +kernel
lemma a_one : a 1 = 0 := by decide +kernel
lemma a_two : a 2 = 10101 := by decide +kernel
lemma a_three : a 3 = 1110111 := by decide +kernel
lemma a_four : a 4 = 111111111 := by decide +kernel
lemma a_five : a 5 = 11111111111 := by decide +kernel

lemma rec_ge_six (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega]
  have h6 := a_all (j + 6) (by omega)
  have h5 := a_all (j + 5) (by omega)
  have h4 := a_all (j + 4) (by omega)
  have p6 : (10 : ℤ) ^ (2 * (j + 6) + 1) = 10 ^ (2 * (j + 4) + 1) * 10 ^ 4 := by
    rw [← pow_add]; ring_nf
  have p5 : (10 : ℤ) ^ (2 * (j + 5) + 1) = 10 ^ (2 * (j + 4) + 1) * 10 ^ 2 := by
    rw [← pow_add]; ring_nf
  rw [p6] at h6
  rw [p5] at h5
  have key : (10 - 1 : ℤ) * ((a (j + 6) : ℤ) - 101 * a (j + 5) + 100 * a (j + 4)) = 0 := by
    linear_combination h6 - 101 * h5 + 100 * h4
  have hne : (10 - 1 : ℤ) ≠ 0 := by norm_num
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith

/-- The range printed in the entry (n > 3) is a slip: the recurrence fails at n = 5. -/
theorem recurrence_fails_at_five : ¬ ((a 5 : ℤ) = 101 * a (5 - 1) - 100 * a (5 - 2)) := by
  rw [show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, a_five, a_four, a_three]; norm_num

end OMA.A267876Proof

open OMA.S_oeis_a267876 PowerSeries OMA.A267876Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a267876.main := by
  refine ⟨rec_ge_six, ?_⟩
  have ha0 : (a 0 : ℤ) = 1 := by rw [a_zero]; rfl
  have ha1 : (a 1 : ℤ) = 0 := by rw [a_one]; rfl
  have ha2 : (a 2 : ℤ) = 10101 := by rw [a_two]; rfl
  have ha3 : (a 3 : ℤ) = 1110111 := by rw [a_three]; rfl
  have ha4 : (a 4 : ℤ) = 111111111 := by rw [a_four]; rfl
  have ha5 : (a 5 : ℤ) = 11111111111 := by rw [a_five]; rfl
  rw [show ((1 - X) * (1 - 100 * X) : ℤ⟦X⟧) = 1 - C 101 * X ^ 1 + C 100 * X ^ 2 by
        simp only [map_ofNat]; ring,
      show ∀ f : ℤ⟦X⟧, f * (1 - C 101 * X ^ 1 + C 100 * X ^ 2) =
        f - C 101 * (f * X ^ 1) + C 100 * (f * X ^ 2) by intro f; ring,
      show ((1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ)) = 1 - C 101 * X ^ 1 + C 10201 * X ^ 2 + C 89910 * X ^ 3 - C 100000 * X ^ 5 by
        simp only [map_ofNat]; ring]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C]
  rcases (by omega : m ≤ 5 ∨ 6 ≤ m) with hm | hm
  · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]
  · split_ifs <;> first | omega | linarith [rec_ge_six m (by omega)]
