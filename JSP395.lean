/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Root module for JSP-000395 (Erdős Problem #488):
"How do the densities of multiples of a given finite integer set compare across different intervals?"

Main results formalized in pure Lean 4 + Mathlib (zero `sorry`, zero custom axioms):
1. `JSP395.singleton_density_lt_two` & `JSP395.singleton_constant_two_sharp`:
   For every singleton `A = {a}` (`a ≥ 2`) and `m > n ≥ a`, `m_A(m) < 2 * m_A(n)`,
   and the constant `2` is sharp (`sup = 2`).
2. `JSP395.primorial_sq_le_four_two_pow_totient_sq`:
   Elementary Wallis-product lower bound `(primorial C)^2 ≤ 4 * 2^C * φ(primorial C)^2`
   (eliminating analytic Mertens' theorem).
3. `JSP395.bloom_unbounded_density_ratio` & `JSP395.bloom_unbounded_density_ratio_real`:
   Thomas F. Bloom's 13 December 2026 theorem (`erdosproblems.com/488`): for every threshold
   `X` (over `ℚ` or `ℝ`), there exist a finite nonempty `A ⊂ ℕ` (`0 ∉ A`, `1 ∉ A`) and
   `m > n = max A` such that `m_A(m) > X * m_A(n)`. Thus no finite universal constant `c`
   bounds `m_A(m) / m_A(n)` across intervals `m > n ≥ max A`.
4. `JSP395.not_erdos_488`:
   Direct refutation `¬ Erdos488.Erdos488Prop` matching `FormalConjectures/ErdosProblems/488.lean`.
-/
import JSP395.Statement
import JSP395.Singleton
import JSP395.WallisTotient
import JSP395.BloomUnbounded
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic

namespace JSP395

/-- Real-valued density `m_A(x) = |{1 ≤ k ≤ x : ∃ a ∈ A, a ∣ k}| / x ∈ ℝ`. -/
noncomputable def multipleDensityReal (A : Finset ℕ) (x : ℕ) : ℝ :=
  (multipleCount A x : ℝ) / (x : ℝ)

lemma multipleDensityReal_eq_cast (A : Finset ℕ) (x : ℕ) :
    multipleDensityReal A x = (multipleDensity A x : ℝ) := by
  unfold multipleDensityReal multipleDensity
  push_cast
  rfl

/-- Real-valued formulation of Thomas F. Bloom's unbounded density-ratio theorem:
For every real constant `X : ℝ`, there exist a finite nonempty set `A ⊂ ℕ` (`0 ∉ A`, `1 ∉ A`)
and interval endpoints `m > n = max A` such that `X * m_A(n) < m_A(m)` in `ℝ`. -/
theorem bloom_unbounded_density_ratio_real (X : ℝ) :
    ∃ (A : Finset ℕ) (n m : ℕ),
      A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      n < m ∧ A.max = (n : WithBot ℕ) ∧
      0 < multipleDensityReal A n ∧
      X * multipleDensityReal A n < multipleDensityReal A m := by
  obtain ⟨q, hXq⟩ := exists_rat_gt X
  obtain ⟨A, n, m, hne, h0, h1, hnm, hmax, hpos, hgt⟩ := bloom_unbounded_density_ratio q
  refine ⟨A, n, m, hne, h0, h1, hnm, hmax, ?_, ?_⟩
  · rw [multipleDensityReal_eq_cast]
    exact_mod_cast hpos
  · rw [multipleDensityReal_eq_cast, multipleDensityReal_eq_cast]
    have hpos_r : (0 : ℝ) < (multipleDensity A n : ℝ) := by exact_mod_cast hpos
    have hgt_r : (q : ℝ) * (multipleDensity A n : ℝ) < (multipleDensity A m : ℝ) := by
      exact_mod_cast hgt
    exact lt_trans (mul_lt_mul_of_pos_right hXq hpos_r) hgt_r

/-- Consequence answering JSP-000395 directly: no real constant `c : ℝ` satisfies
`m_A(m) ≤ c * m_A(n)` for all finite nonempty `A ⊂ ℕ \ {0, 1}` and all `m > n ≥ max A`. -/
theorem no_universal_interval_density_constant :
    ¬ ∃ c : ℝ, ∀ (A : Finset ℕ), A.Nonempty → 0 ∉ A → 1 ∉ A →
      ∀ n m : ℕ, n < m → A.max ≤ (n : WithBot ℕ) →
        multipleDensityReal A m ≤ c * multipleDensityReal A n := by
  rintro ⟨c, hc⟩
  obtain ⟨A, n, m, hne, h0, h1, hnm, hmax, _, hgt⟩ := bloom_unbounded_density_ratio_real c
  have hle := hc A hne h0 h1 n m hnm (le_of_eq hmax)
  linarith

end JSP395
