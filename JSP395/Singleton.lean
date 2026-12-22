/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Sharp positive bound for singletons (`|A| = 1`):
For every `a ≥ 2` and `m > n ≥ a`, `m_{a}(m) < 2 * m_{a}(n)`,
and the constant `2` cannot be replaced by any smaller constant `2 - ε`.
-/
import JSP395.Statement
import Mathlib.Tactic.Positivity

namespace JSP395

/-- For a singleton `{a}` with `a > 0`, `|{1 ≤ k ≤ x : a ∣ k}| = x / a`. -/
theorem singleton_multipleCount {a : ℕ} (ha : 0 < a) (x : ℕ) :
    multipleCount {a} x = x / a := by
  unfold multipleCount
  have hbij : ((Finset.Icc 1 x).filter (fun k => ∃ b ∈ ({a} : Finset ℕ), b ∣ k)) =
      (Finset.Icc 1 (x / a)).image (fun q => q * a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, exists_eq_left,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkx⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, mul_comm q a⟩
      · by_contra hq0
        have hq : q = 0 := by omega
        subst hq
        omega
      · exact (Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using hkx)
    · rintro ⟨q, ⟨hq1, hqx⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨q, mul_comm q a⟩⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.le_div_iff_mul_le ha).1 hqx
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro q₁ q₂ hq
    exact Nat.eq_of_mul_eq_mul_right ha hq

/-- Erdős's `< 2` inequality holds unconditionally for every singleton `{a}` (`a ≥ 2`). -/
theorem singleton_density_lt_two {a n m : ℕ} (ha : 2 ≤ a) (han : a ≤ n) (hnm : n < m) :
    multipleDensity {a} m < 2 * multipleDensity {a} n := by
  have ha0 : 0 < a := by omega
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  unfold multipleDensity
  rw [singleton_multipleCount ha0 m, singleton_multipleCount ha0 n]
  have hqn : 1 ≤ n / a := Nat.div_pos han ha0
  have hdiv_n : n < (2 * (n / a)) * a := by
    have hrem : n % a < a := Nat.mod_lt n ha0
    have hdecomp : a * (n / a) + n % a = n := Nat.div_add_mod n a
    have h1 : n < (n / a + 1) * a := by nlinarith
    have h2 : n / a + 1 ≤ 2 * (n / a) := by omega
    nlinarith
  have hdiv_m : (m / a) * a ≤ m := Nat.div_mul_le_self m a
  have hnat : (m / a) * n < 2 * (n / a) * m := by
    have hmul1 : (m / a) * a * n ≤ m * n := Nat.mul_le_mul_right n hdiv_m
    have hmul2 : m * n < m * ((2 * (n / a)) * a) := Nat.mul_lt_mul_of_pos_left hdiv_n hm0
    have hcomb : (m / a * n) * a < (2 * (n / a) * m) * a := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hcomb
  have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
  have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm0
  have hrat : ((m / a : ℕ) : ℚ) * (n : ℚ) < 2 * ((n / a : ℕ) : ℚ) * (m : ℚ) := by
    exact_mod_cast hnat
  rw [mul_div_assoc', div_lt_div_iff₀ hm_q hn_q]
  linarith

/-- Explicit Archimedean bound on `ℚ`: `q < q.num.natAbs + 1`. -/
lemma rat_lt_natAbs_num_succ (q : ℚ) : q < ((q.num.natAbs + 1 : ℕ) : ℚ) := by
  let N : ℕ := q.num.natAbs
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hden_ge : (1 : ℚ) ≤ (q.den : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 q.den_nz
  change q < ((N + 1 : ℕ) : ℚ)
  rw [← Rat.num_div_den q, div_lt_iff₀ hden_pos]
  have hnum_int : q.num < ((N + 1 : ℕ) : ℤ) := by
    dsimp [N]
    omega
  have hnum_q : (q.num : ℚ) < ((N + 1 : ℕ) : ℚ) := by exact_mod_cast hnum_int
  have hnn : (0 : ℚ) ≤ ((N + 1 : ℕ) : ℚ) := by positivity
  nlinarith

/-- Sharpness of the constant `2` on singletons: at `n = 2a - 1` and `m = 2a`,
`m_{a}(2a) / m_{a}(2a - 1) = (2a - 1) / a`, exceeding `2 - ε` for every `ε > 0`. -/
theorem singleton_constant_two_sharp (ε : ℚ) (hε : 0 < ε) :
    ∃ a : ℕ, 2 ≤ a ∧
      (2 - ε) * multipleDensity {a} (2 * a - 1) < multipleDensity {a} (2 * a) := by
  let K : ℕ := (1 / ε).num.natAbs + 1
  have hK : 1 / ε < (K : ℚ) := rat_lt_natAbs_num_succ (1 / ε)
  let a : ℕ := max 2 (K + 1)
  refine ⟨a, le_max_left 2 (K + 1), ?_⟩
  have ha2 : 2 ≤ a := le_max_left 2 (K + 1)
  have haK : K + 1 ≤ a := le_max_right 2 (K + 1)
  have ha0 : 0 < a := by omega
  unfold multipleDensity
  rw [singleton_multipleCount ha0 (2 * a - 1), singleton_multipleCount ha0 (2 * a)]
  have hdiv1 : (2 * a - 1) / a = 1 := by
    have h1 : 1 * a ≤ 2 * a - 1 := by omega
    have h2 : 2 * a - 1 < (1 + 1) * a := by omega
    exact Nat.div_eq_of_lt_le h1 h2
  have hdiv2 : (2 * a) / a = 2 := Nat.mul_div_cancel 2 ha0
  rw [hdiv1, hdiv2]
  have ha2_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
  have hcast : ((2 * a - 1 : ℕ) : ℚ) = 2 * (a : ℚ) - 1 := by
    have hle : 1 ≤ 2 * a := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have h2a_cast : ((2 * a : ℕ) : ℚ) = 2 * (a : ℚ) := by push_cast; ring
  have hKa : 1 / ε < (a : ℚ) := by
    have : (K : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : K < a)
    linarith
  have hεa : 1 < ε * (a : ℚ) := by
    have := (div_lt_iff₀ hε).1 hKa
    linarith
  rw [hcast, h2a_cast]
  push_cast
  rw [mul_one_div]
  have h2aq : (0 : ℚ) < 2 * (a : ℚ) := by linarith
  have h2a1q : (0 : ℚ) < 2 * (a : ℚ) - 1 := by linarith
  rw [div_lt_div_iff₀ h2a1q h2aq]
  nlinarith

end JSP395
