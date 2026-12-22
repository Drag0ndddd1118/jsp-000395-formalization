/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Elementary Wallis-product lower bound for Euler's totient on primorials `Q(C) = ∏_{p ≤ 2^C} p`
without analytic Mertens' theorem:
  `(primorial C) ^ 2 ≤ 4 * 2 ^ C * (primorial C).totient ^ 2`
and Bertrand-based primorial growth `2 ^ C < primorial C`.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace JSP395

/-- All primes in `[2, 2^C]`. -/
def allPrimes (C : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2 ^ C)).filter Nat.Prime

/-- All odd primes in `[3, 2^C]`. -/
def oddPrimes (C : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 ^ C)).filter Nat.Prime

/-- Primorial `Q(C) = ∏_{p ∈ allPrimes C} p`. -/
def primorial (C : ℕ) : ℕ :=
  ∏ p ∈ allPrimes C, p

lemma two_not_mem_oddPrimes (C : ℕ) : 2 ∉ oddPrimes C := by
  simp [oddPrimes]

lemma allPrimes_eq_insert_two {C : ℕ} (hC : 2 ≤ C) :
    allPrimes C = insert 2 (oddPrimes C) := by
  have h4 : 4 ≤ 2 ^ C := by
    have : 2 ^ 2 ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) hC
    norm_num at this ⊢
    exact this
  ext p
  simp only [allPrimes, oddPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hp2, hpM⟩, hpr⟩
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr ⟨⟨by omega, hpM⟩, hpr⟩
  · rintro (rfl | ⟨⟨hp3, hpM⟩, hpr⟩)
    · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
    · exact ⟨⟨by omega, hpM⟩, hpr⟩

lemma prime_coprime_prod_of_not_mem {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime) (hnot : p ∉ S) :
    p.Coprime (∏ q ∈ S, q) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons q T hqT ih =>
    rw [Finset.prod_cons]
    have hq_pr : q.Prime := hS q (Finset.mem_cons_self q T)
    have hne : p ≠ q := by
      intro heq
      subst heq
      exact hnot (Finset.mem_cons_self p T)
    have hcop_pq : p.Coprime q := (hp.coprime_iff_not_dvd).2 (by
      intro hdvd
      exact hne (((Nat.dvd_prime hq_pr).1 hdvd).resolve_left hp.ne_one))
    have hcop_pT : p.Coprime (∏ x ∈ T, x) :=
      ih (fun x hx => hS x (Finset.mem_cons.2 (Or.inr hx)))
        (fun hpT => hnot (Finset.mem_cons.2 (Or.inr hpT)))
    exact hcop_pq.mul_right hcop_pT

/-- Euler's totient of a product of distinct primes equals `∏ (p - 1)`. -/
theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hp : p.Prime := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_cons.2 (Or.inr hq))
    have hcop : p.Coprime (∏ q ∈ T, q) := prime_coprime_prod_of_not_mem hp hT hpT
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hT]

/-- Wallis polynomial telescoping bound: `(2K + 1) * (∏_{j=1}^K 2j)^2 ≥ (∏_{j=1}^K (2j + 1))^2`. -/
lemma wallis_odd_sq_le (K : ℕ) :
    (∏ j ∈ Finset.Icc 1 K, (2 * j + 1)) ^ 2 ≤
      (2 * K + 1) * (∏ j ∈ Finset.Icc 1 K, (2 * j)) ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
    set A := ∏ j ∈ Finset.Icc 1 k, (2 * j + 1)
    set B := ∏ j ∈ Finset.Icc 1 k, (2 * j)
    calc
      ((2 * (k + 1) + 1) * A) ^ 2
          = (2 * k + 3) ^ 2 * A ^ 2 := by ring
      _ ≤ (2 * k + 3) ^ 2 * ((2 * k + 1) * B ^ 2) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 * k + 3) * ((2 * k + 1) * (2 * k + 3)) * B ^ 2 := by ring
      _ ≤ (2 * k + 3) * (2 * (k + 1)) ^ 2 * B ^ 2 := by
          have h1 : (2 * k + 1) * (2 * k + 3) ≤ (2 * (k + 1)) ^ 2 := by nlinarith
          have h2 : (2 * k + 3) * ((2 * k + 1) * (2 * k + 3)) ≤
              (2 * k + 3) * (2 * (k + 1)) ^ 2 := Nat.mul_le_mul_left _ h1
          exact Nat.mul_le_mul_right _ h2
      _ = (2 * (k + 1) + 1) * ((2 * (k + 1) * B) ^ 2) := by ring

/-- Monotonicity of fraction products over a subset `S ⊆ T`:
`(∏_{x ∈ T} (x - 1)) * (∏_{p ∈ S} p) ≤ (∏_{p ∈ S} (p - 1)) * (∏_{x ∈ T} x)`. -/
lemma subset_fraction_cross_le {S T : Finset ℕ} (hST : S ⊆ T) :
    (∏ x ∈ T, (x - 1)) * (∏ p ∈ S, p) ≤ (∏ p ∈ S, (p - 1)) * (∏ x ∈ T, x) := by
  have hsplit1 : ∏ x ∈ T, (x - 1) = (∏ x ∈ S, (x - 1)) * (∏ x ∈ T \ S, (x - 1)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  have hsplit2 : ∏ x ∈ T, x = (∏ x ∈ S, x) * (∏ x ∈ T \ S, x) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  rw [hsplit1, hsplit2]
  have hle : ∏ x ∈ T \ S, (x - 1) ≤ ∏ x ∈ T \ S, x :=
    Finset.prod_le_prod (fun x _ => Nat.sub_le x 1)
  calc
    (∏ x ∈ S, (x - 1)) * (∏ x ∈ T \ S, (x - 1)) * (∏ p ∈ S, p)
        = ((∏ x ∈ S, (x - 1)) * (∏ p ∈ S, p)) * (∏ x ∈ T \ S, (x - 1)) := by ring
    _ ≤ ((∏ x ∈ S, (x - 1)) * (∏ p ∈ S, p)) * (∏ x ∈ T \ S, x) :=
        Nat.mul_le_mul_left _ hle
    _ = (∏ p ∈ S, (p - 1)) * ((∏ x ∈ S, x) * (∏ x ∈ T \ S, x)) := by ring

/-- Main elementary totient lower bound on `primorial C`:
`(primorial C)^2 ≤ 4 * 2^C * (primorial C).totient^2` for all `C ≥ 2`. -/
theorem primorial_sq_le_four_two_pow_totient_sq {C : ℕ} (hC : 2 ≤ C) :
    (primorial C) ^ 2 ≤ 4 * 2 ^ C * (primorial C).totient ^ 2 := by
  have hall_pr : ∀ p ∈ allPrimes C, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  have hQ_eq : primorial C = 2 * ∏ p ∈ oddPrimes C, p := by
    unfold primorial
    rw [allPrimes_eq_insert_two hC, Finset.prod_insert (two_not_mem_oddPrimes C)]
  have htot_eq : (primorial C).totient = ∏ p ∈ oddPrimes C, (p - 1) := by
    unfold primorial
    rw [totient_prod_primes _ hall_pr, allPrimes_eq_insert_two hC,
      Finset.prod_insert (two_not_mem_oddPrimes C)]
    simp
  let K : ℕ := 2 ^ (C - 1) - 1
  have h2K : 2 * K + 1 = 2 ^ C - 1 := by
    have hpow : 2 ^ C = 2 * 2 ^ (C - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ C), pow_succ']
    have hge : 1 ≤ 2 ^ (C - 1) := Nat.one_le_two_pow
    dsimp [K]
    omega
  let odds : Finset ℕ := (Finset.Icc 1 K).image (fun j => 2 * j + 1)
  have hsub : oddPrimes C ⊆ odds := by
    intro p hp
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp3, hpM⟩, hpr⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    simp only [odds, Finset.mem_image, Finset.mem_Icc]
    refine ⟨p / 2, ⟨by omega, ?_⟩, by omega⟩
    have hp_lt : p < 2 ^ C := by
      by_contra hge
      have heq : p = 2 ^ C := by omega
      have h2dvd : 2 ∣ 2 ^ C := dvd_pow_self 2 (by omega)
      rw [← heq] at h2dvd
      have := (Nat.dvd_prime hpr).1 h2dvd
      omega
    omega
  have hcross := subset_fraction_cross_le hsub
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro a b hab
    dsimp at hab
    omega
  have hodds_prod : ∏ x ∈ odds, x = ∏ j ∈ Finset.Icc 1 K, (2 * j + 1) := by
    dsimp [odds]
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  have hodds_sub : ∏ x ∈ odds, (x - 1) = ∏ j ∈ Finset.Icc 1 K, (2 * j) := by
    dsimp [odds]
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    rfl
  set P_odd := ∏ p ∈ oddPrimes C, p
  set Phi_odd := ∏ p ∈ oddPrimes C, (p - 1)
  set A_odd := ∏ j ∈ Finset.Icc 1 K, (2 * j + 1)
  set B_even := ∏ j ∈ Finset.Icc 1 K, (2 * j)
  have hcross' : B_even * P_odd ≤ Phi_odd * A_odd := by
    simpa [P_odd, Phi_odd, A_odd, B_even, hodds_prod, hodds_sub] using hcross
  have hA_pos : 0 < A_odd ^ 2 := by
    have h1 : 0 < A_odd := Finset.prod_pos (fun j _ => by omega)
    exact pow_pos h1 2
  have hwallis : A_odd ^ 2 ≤ 2 ^ C * B_even ^ 2 := by
    calc
      A_odd ^ 2 ≤ (2 * K + 1) * B_even ^ 2 := wallis_odd_sq_le K
      _ ≤ 2 ^ C * B_even ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hsq : (B_even * P_odd) ^ 2 ≤ (Phi_odd * A_odd) ^ 2 :=
    Nat.pow_le_pow_left hcross' 2
  have hchain : P_odd ^ 2 * A_odd ^ 2 ≤ 2 ^ C * Phi_odd ^ 2 * A_odd ^ 2 := by
    calc
      P_odd ^ 2 * A_odd ^ 2 ≤ P_odd ^ 2 * (2 ^ C * B_even ^ 2) :=
          Nat.mul_le_mul_left _ hwallis
      _ = 2 ^ C * (B_even * P_odd) ^ 2 := by ring
      _ ≤ 2 ^ C * (Phi_odd * A_odd) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = 2 ^ C * Phi_odd ^ 2 * A_odd ^ 2 := by ring
  have hP_le : P_odd ^ 2 ≤ 2 ^ C * Phi_odd ^ 2 :=
    Nat.le_of_mul_le_mul_right hchain hA_pos
  rw [htot_eq, hQ_eq]
  change (2 * P_odd) ^ 2 ≤ 4 * 2 ^ C * Phi_odd ^ 2
  nlinarith

/-- By Bertrand's postulate, `2 ^ C < primorial C` for all `C ≥ 2`. -/
theorem two_pow_lt_primorial {C : ℕ} (hC : 2 ≤ C) : 2 ^ C < primorial C := by
  have hne : 2 ^ (C - 1) ≠ 0 := by positivity
  obtain ⟨p, hp_pr, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (C - 1)) hne
  have h2pow : 2 * 2 ^ (C - 1) = 2 ^ C := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ C)]
  rw [h2pow] at hp_le
  have h2_le : 2 ≤ 2 ^ (C - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (C - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hp_mem : p ∈ allPrimes C := by
    simp only [allPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hp_le⟩, hp_pr⟩
  have h2_mem : 2 ∈ allPrimes C := by
    simp only [allPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have hsub : ({2, p} : Finset ℕ) ⊆ allPrimes C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2_mem
    · exact hp_mem
  have h1le : ∀ q ∈ allPrimes C, 1 ≤ q := by
    intro q hq
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    omega
  have hprod_le : (∏ q ∈ ({2, p} : Finset ℕ), q) ≤ primorial C :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun q hq _ => h1le q hq)
  have h2_ne_p : 2 ≠ p := by omega
  rw [Finset.prod_pair h2_ne_p] at hprod_le
  nlinarith

end JSP395
