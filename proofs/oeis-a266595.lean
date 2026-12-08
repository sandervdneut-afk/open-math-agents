import OMAStatements.S_oeis_a266595

/-!
# OEIS A266595: the intended conjecture, with the recurrence for n ≥ 6

The statement file on this branch changes one thing: the range of the recurrence (5 < n instead
of 4 < n). As printed in the entry the recurrence fails at n = 5; see issue 222774.
This file proves the corrected statement in full.
-/

namespace OMA.A266595Proof

open OMA.S_oeis_a266595 PowerSeries

/-- Rule 37 = 0b00100101: ON exactly for the neighbourhoods 000, 010, 101. -/
lemma eca37 (l c r : Bool) :
    eca 37 l c r = ((!l && !c && !r) || (!l && c && !r) || (l && !c && r)) := by
  cases l <;> cases c <;> cases r <;> decide

/-- Stage 1: ON at 0 and on the background |i| ≥ 2. -/
lemma state_one (i : ℤ) : state 1 i = (decide (i = 0) || !decide (-1 ≤ i ∧ i ≤ 1)) := by
  rw [state, eca37]
  simp only [state]
  rcases (by omega : i ≤ -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | rfl | rfl | rfl | h
  · have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    have h4 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    rw [h1, h2, h3, h4]; rfl
  all_goals try decide
  · have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    have h4 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    rw [h1, h2, h3, h4]; rfl

lemma state_two (i : ℤ) : state 2 i = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [state, eca37, state_one, state_one, state_one]
  rcases (by omega : i ≤ -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i)
    with h | rfl | rfl | rfl | rfl | rfl | h
  · have a1 : decide (i - 1 = 0) = false := by simp; omega
    have a2 : decide (i = 0) = false := by simp; omega
    have a3 : decide (i + 1 = 0) = false := by simp; omega
    have b1 : decide (-1 ≤ i - 1 ∧ i - 1 ≤ 1) = false := by simp; omega
    have b2 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    have b3 : decide (-1 ≤ i + 1 ∧ i + 1 ≤ 1) = false := by simp; omega
    rw [a1, a2, a3, b1, b2, b3]; rfl
  all_goals try decide
  · have a1 : decide (i - 1 = 0) = false := by simp; omega
    have a2 : decide (i = 0) = false := by simp; omega
    have a3 : decide (i + 1 = 0) = false := by simp; omega
    have b1 : decide (-1 ≤ i - 1 ∧ i - 1 ≤ 1) = false := by simp; omega
    have b2 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    have b3 : decide (-1 ≤ i + 1 ∧ i + 1 ≤ 1) = false := by simp; omega
    rw [a1, a2, a3, b1, b2, b3]; rfl

/-- Even shape → odd shape. -/
lemma step_even (s : ℤ → Bool) (hs : ∀ i, s i = decide (-1 ≤ i ∧ i ≤ 1)) (i : ℤ) :
    eca 37 (s (i - 1)) (s i) (s (i + 1)) = !decide (-2 ≤ i ∧ i ≤ 2) := by
  rw [hs, hs, hs, eca37]
  rcases (by omega : i ≤ -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i)
    with h | rfl | rfl | rfl | rfl | rfl | h
  · have b1 : decide (-1 ≤ i - 1 ∧ i - 1 ≤ 1) = false := by simp; omega
    have b2 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    have b3 : decide (-1 ≤ i + 1 ∧ i + 1 ≤ 1) = false := by simp; omega
    have c : decide (-2 ≤ i ∧ i ≤ 2) = false := by simp; omega
    rw [b1, b2, b3, c]; rfl
  all_goals try decide
  · have b1 : decide (-1 ≤ i - 1 ∧ i - 1 ≤ 1) = false := by simp; omega
    have b2 : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    have b3 : decide (-1 ≤ i + 1 ∧ i + 1 ≤ 1) = false := by simp; omega
    have c : decide (-2 ≤ i ∧ i ≤ 2) = false := by simp; omega
    rw [b1, b2, b3, c]; rfl

/-- Odd shape → even shape. -/
lemma step_odd (s : ℤ → Bool) (hs : ∀ i, s i = !decide (-2 ≤ i ∧ i ≤ 2)) (i : ℤ) :
    eca 37 (s (i - 1)) (s i) (s (i + 1)) = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [hs, hs, hs, eca37]
  rcases (by omega : i ≤ -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i)
    with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · have b1 : decide (-2 ≤ i - 1 ∧ i - 1 ≤ 2) = false := by simp; omega
    have b2 : decide (-2 ≤ i ∧ i ≤ 2) = false := by simp; omega
    have b3 : decide (-2 ≤ i + 1 ∧ i + 1 ≤ 2) = false := by simp; omega
    have c : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    rw [b1, b2, b3, c]; rfl
  all_goals try decide
  · have b1 : decide (-2 ≤ i - 1 ∧ i - 1 ≤ 2) = false := by simp; omega
    have b2 : decide (-2 ≤ i ∧ i ≤ 2) = false := by simp; omega
    have b3 : decide (-2 ≤ i + 1 ∧ i + 1 ≤ 2) = false := by simp; omega
    have c : decide (-1 ≤ i ∧ i ≤ 1) = false := by simp; omega
    rw [b1, b2, b3, c]; rfl

/-- The shape theorem. -/
lemma shape (k : ℕ) :
    (∀ i, state (2 * k + 2) i = decide (-1 ≤ i ∧ i ≤ 1)) ∧
    (∀ i, state (2 * k + 3) i = !decide (-2 ≤ i ∧ i ≤ 2)) := by
  induction k with
  | zero =>
    refine ⟨fun i => by simpa using state_two i, fun i => ?_⟩
    show state (2 + 1) i = _
    rw [state]; exact step_even _ state_two i
  | succ k ih =>
    have he : ∀ i, state (2 * (k + 1) + 2) i = decide (-1 ≤ i ∧ i ≤ 1) := by
      intro i
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, state]
      exact step_odd _ ih.2 i
    refine ⟨he, fun i => ?_⟩
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by ring, state]
    exact step_even _ he i

lemma a_even (k : ℕ) : a (2 * k + 2) = 4 * k + 2 := by
  have hf : (Finset.range (2 * (2 * k + 2) + 1)).filter
      (fun i : ℕ => state (2 * k + 2) ((i : ℤ) - ((2 * k + 2 : ℕ) : ℤ)) = false)
      = Finset.range (2 * (2 * k + 2) + 1) \ Finset.Icc (2 * k + 1) (2 * k + 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc, (shape k).1,
      decide_eq_false_iff_not]
    push_cast
    omega
  have hsub : Finset.Icc (2 * k + 1) (2 * k + 3) ⊆ Finset.range (2 * (2 * k + 2) + 1) := by
    intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_range, Nat.card_Icc] at hc
  simp only [a, white]
  rw [hf]
  omega

lemma a_odd (k : ℕ) : a (2 * k + 3) = 5 := by
  have hf : (Finset.range (2 * (2 * k + 3) + 1)).filter
      (fun i : ℕ => state (2 * k + 3) ((i : ℤ) - ((2 * k + 3 : ℕ) : ℤ)) = false)
      = Finset.Icc (2 * k + 1) (2 * k + 5) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, (shape k).2]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    push_cast
    omega
  simp only [a, white]
  rw [hf, Nat.card_Icc]
  omega

lemma a_zero : a 0 = 0 := by decide
lemma a_one : a 1 = 2 := by decide

/-- Even n ≥ 2: a(n) = 2n - 2. -/
lemma a_ev (n : ℕ) (hn : 1 < n) (h : n % 2 = 0) : (a n : ℤ) = 2 * n - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
  rw [a_even]; push_cast; ring

/-- Odd n ≥ 3: a(n) = 5. -/
lemma a_od (n : ℕ) (hn : 1 < n) (h : n % 2 = 1) : (a n : ℤ) = 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
  rw [a_odd]; norm_num

/-- For n ≥ 6 the second difference a(n) - 2a(n-2) + a(n-4) vanishes. -/
lemma second_diff (m : ℕ) (hm : 6 ≤ m) : (a m : ℤ) - 2 * a (m - 2) + a (m - 4) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [a_ev m (by omega) h, a_ev (m - 2) (by omega) (by omega), a_ev (m - 4) (by omega) (by omega)]
    omega
  · rw [a_od m (by omega) h, a_od (m - 2) (by omega) (by omega), a_od (m - 4) (by omega) (by omega)]
    norm_num

/-- The corrected statement: Barker's closed form (n > 1), his recurrence from n = 6 on, and his
generating function, plus the failure of the recurrence at n = 5. -/
theorem corrected :
    (∀ n : ℕ, 1 < n → 2 * (a n : ℤ) = 2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 2) - a (n - 4)) ∧
    ¬ ((a 5 : ℤ) = 2 * a 3 - a 1) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  have ha2 : (a 2 : ℤ) = 2 := a_ev 2 (by norm_num) (by norm_num)
  have ha3 : (a 3 : ℤ) = 5 := a_od 3 (by norm_num) (by norm_num)
  have ha4 : (a 4 : ℤ) = 6 := a_ev 4 (by norm_num) (by norm_num)
  have ha5 : (a 5 : ℤ) = 5 := a_od 5 (by norm_num) (by norm_num)
  have ha0 : (a 0 : ℤ) = 0 := by rw [a_zero]; rfl
  have ha1 : (a 1 : ℤ) = 2 := by rw [a_one]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [a_ev n hn h, (Nat.even_iff.mpr h).neg_one_pow]; ring
    · rw [a_od n hn h, (Nat.odd_iff.mpr h).neg_one_pow]; ring
  · intro n hn
    have := second_diff n (by omega)
    linarith
  · rw [ha5, ha3, ha1]; norm_num
  · rw [show (1 - X) ^ 2 * (1 + X) ^ 2 = (1 - C 2 * X ^ 2 + X ^ 4 : ℤ⟦X⟧) by
          simp only [map_ofNat]; ring,
        show (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : ℤ⟦X⟧) =
          C 2 * X + C 2 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 - C 3 * X ^ 5 by
          simp only [map_ofNat]; ring,
        show ∀ f : ℤ⟦X⟧, f * (1 - C 2 * X ^ 2 + X ^ 4) = f - C 2 * (f * X ^ 2) + f * X ^ 4 by
          intro f; ring]
    ext m
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_X,
      coeff_C]
    rcases (by omega : m ≤ 5 ∨ 6 ≤ m) with hm | hm
    · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]
    · split_ifs <;> first | omega | linarith [second_diff m hm]

/-- The range printed in the entry (n > 4) is a slip: the recurrence fails at n = 5. -/
theorem recurrence_fails_at_five : ¬ ((a 5 : ℤ) = 2 * a (5 - 2) - a (5 - 4)) :=
  corrected.2.2.1

end OMA.A266595Proof

open OMA.S_oeis_a266595 PowerSeries OMA.A266595Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a266595.main :=
  ⟨corrected.1, corrected.2.1, corrected.2.2.2⟩
