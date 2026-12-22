/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Complete Lean 4 formalization of Thomas F. Bloom's unbounded density-ratio theorem
(13 December 2026, erdosproblems.com/488) resolving JSP-000395 / Erdős Problem #488:
For every rational threshold `X`, there exist a finite nonempty `A ⊂ ℕ` (`0 ∉ A`, `1 ∉ A`)
and `m > n = max A` such that `X * m_A(n) < m_A(m)`.
In particular, `¬ Erdos488.Erdos488Prop`.
-/
import JSP395.Statement
import JSP395.Singleton
import JSP395.WallisTotient
import Mathlib.Data.Nat.Factorization.Basic

namespace JSP395

/-- Exponent of `p` dividing `d` (for `p ≥ 2`, `d > 0`). -/
def pVal (p d : ℕ) : ℕ :=
  if _h : 2 ≤ p ∧ 0 < d ∧ p ∣ d then 1 + pVal p (d / p) else 0
termination_by d
decreasing_by exact Nat.div_lt_self _h.2.1 _h.1

/-- `p`-free cofactor of `d` after dividing out all powers of `p`. -/
def pCompl (p d : ℕ) : ℕ :=
  if _h : 2 ≤ p ∧ 0 < d ∧ p ∣ d then pCompl p (d / p) else d
termination_by d
decreasing_by exact Nat.div_lt_self _h.2.1 _h.1

lemma pVal_pCompl_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ d : ℕ, 0 < d →
      p ^ pVal p d * pCompl p d = d ∧ 0 < pCompl p d ∧ ¬ (p ∣ pCompl p d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    rw [pVal, pCompl]
    by_cases hdvd : p ∣ d
    · have hcond : 2 ≤ p ∧ 0 < d ∧ p ∣ d := ⟨hp, hd, hdvd⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]
      have hlt : d / p < d := Nat.div_lt_self hd hp
      have hdiv_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hdvd) (by omega)
      obtain ⟨hmul, hpos, hndvd⟩ := ih (d / p) hlt hdiv_pos
      refine ⟨?_, hpos, hndvd⟩
      calc
        p ^ (1 + pVal p (d / p)) * pCompl p (d / p)
            = p * (p ^ pVal p (d / p) * pCompl p (d / p)) := by rw [pow_add, pow_one]; ring
        _ = p * (d / p) := by rw [hmul]
        _ = d := Nat.mul_div_cancel' hdvd
    · have hcond : ¬ (2 ≤ p ∧ 0 < d ∧ p ∣ d) := fun hc => hdvd hc.2.2
      rw [dite_eq_right_of_eq_false (eq_false hcond), dite_eq_right_of_eq_false (eq_false hcond), pow_zero, one_mul]
      exact ⟨rfl, hd, hdvd⟩

lemma pCompl_dvd {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) : pCompl p d ∣ d :=
  ⟨p ^ pVal p d, by rw [mul_comm, (pVal_pCompl_spec hp d hd).1]⟩

/-- Decidable predicate: `d > 0` and all prime divisors of `d` belong to `S`. -/
def supportedOn (S : Finset ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ S

instance instDecidableSupportedOn (S : Finset ℕ) : DecidablePred (supportedOn S) :=
  fun d => inferInstanceAs (Decidable (0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ S))

lemma supportedOn_iff {S : Finset ℕ} {d : ℕ} :
    supportedOn S d ↔ 0 < d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ S := by
  unfold supportedOn
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun q hq hdvd => h q ?_⟩
    exact Nat.mem_primeFactors.2 ⟨hq, hdvd, by omega⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun q hq => ?_⟩
    obtain ⟨hq_pr, hdvd, _⟩ := Nat.mem_primeFactors.1 hq
    exact h q hq_pr hdvd

/-- Polynomial upper bound on `S`-smooth positive integers up to `M ≤ 2^E`. -/
lemma card_supportedOn_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M E : ℕ) (hME : M ≤ 2 ^ E) :
    ((Finset.Icc 1 M).filter (supportedOn S)).card ≤ (E + 1) ^ S.card := by
  induction S using Finset.cons_induction with
  | empty =>
    have hsub : (Finset.Icc 1 M).filter (supportedOn ∅) ⊆ {1} := by
      intro d hd
      obtain ⟨_, hd_supp⟩ := Finset.mem_filter.1 hd
      obtain ⟨_, hpr_mem⟩ := supportedOn_iff.1 hd_supp
      rw [Finset.mem_singleton]
      by_contra hd1
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hd1
      exact Finset.notMem_empty p (hpr_mem p hp_pr hp_dvd)
    calc
      ((Finset.Icc 1 M).filter (supportedOn ∅)).card ≤ ({1} : Finset ℕ).card :=
          Finset.card_le_card hsub
      _ = (E + 1) ^ (∅ : Finset ℕ).card := by simp
  | cons p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p T)
    have hp2 : 2 ≤ p := hp.two_le
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_cons.2 (Or.inr hq))
    let target := Finset.range (E + 1) ×ˢ ((Finset.Icc 1 M).filter (supportedOn T))
    let f : ℕ → ℕ × ℕ := fun d => (pVal p d, pCompl p d)
    have hmaps : ∀ d ∈ (Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT)),
        f d ∈ target := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, supportedOn_iff] at hd
      rcases hd with ⟨⟨_, hdM⟩, hd0, hsupp⟩
      obtain ⟨hmul, hc_pos, hc_ndvd⟩ := pVal_pCompl_spec hp2 d hd0
      simp only [target, f, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc, supportedOn_iff]
      refine ⟨?_, ⟨⟨by omega, ?_⟩, hc_pos, ?_⟩⟩
      · have hpow : 2 ^ pVal p d ≤ 2 ^ E := by
          calc
            2 ^ pVal p d ≤ p ^ pVal p d := Nat.pow_le_pow_left hp2 _
            _ ≤ p ^ pVal p d * pCompl p d := Nat.le_mul_of_pos_right _ hc_pos
            _ = d := hmul
            _ ≤ 2 ^ E := le_trans hdM hME
        have hle : pVal p d ≤ E := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow
        omega
      · have hc_le : pCompl p d ≤ d := Nat.le_of_dvd hd0 (pCompl_dvd hp2 hd0)
        omega
      · intro q hq_pr hq_dvd
        have hq_in : q ∈ Finset.cons p T hpT :=
          hsupp q hq_pr (dvd_trans hq_dvd (pCompl_dvd hp2 hd0))
        rcases Finset.mem_cons.1 hq_in with rfl | hqT
        · exact False.elim (hc_ndvd hq_dvd)
        · exact hqT
    have hinj : Set.InjOn f ↑((Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT))) := by
      intro d₁ hd₁ d₂ hd₂ hfeq
      have hd₁' : d₁ ∈ (Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT)) := hd₁
      have hd₂' : d₂ ∈ (Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT)) := hd₂
      have hd₁0 : 0 < d₁ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₁').1).1
      have hd₂0 : 0 < d₂ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₂').1).1
      have h1 : pVal p d₁ = pVal p d₂ := congrArg Prod.fst hfeq
      have h2 : pCompl p d₁ = pCompl p d₂ := congrArg Prod.snd hfeq
      rw [← (pVal_pCompl_spec hp2 d₁ hd₁0).1, ← (pVal_pCompl_spec hp2 d₂ hd₂0).1, h1, h2]
    have hcard_le : ((Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT))).card ≤
        target.card := Finset.card_le_card_of_injOn f hmaps hinj
    calc
      ((Finset.Icc 1 M).filter (supportedOn (Finset.cons p T hpT))).card ≤ target.card := hcard_le
      _ = (E + 1) * ((Finset.Icc 1 M).filter (supportedOn T)).card := by
          simp [target, Finset.card_product]
      _ ≤ (E + 1) * (E + 1) ^ T.card := Nat.mul_le_mul_left _ (ih hT)
      _ = (E + 1) ^ (Finset.cons p T hpT).card := by
          rw [Finset.card_cons, pow_succ']

lemma sq_lt_four_pow (m : ℕ) (hm : 1 ≤ m) : m * m < 2 ^ (2 * m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have h1 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith
      have h2 : 4 * (k * k) < 4 * 2 ^ (2 * k) := Nat.mul_lt_mul_of_pos_left (ih hk1) (by norm_num)
      have h3 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this, pow_add]
        ring
      omega

lemma exp_dominates_poly (C W : ℕ) (hC : 2 ≤ C) :
    ∃ J : ℕ, 1 ≤ J ∧ (C * (J + 1) + 1) ^ W < 2 ^ J := by
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = 3 * C + 3 * W + 4 := ⟨_, rfl⟩
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = 2 ^ (2 * m) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm_sq : m * m < J := by rw [hJ_def]; exact sq_lt_four_pow m hm1
  have hJ1 : 1 ≤ J := by
    have : 1 ≤ m * m := by nlinarith
    omega
  refine ⟨J, hJ1, ?_⟩
  have h2C_lt : 2 * C + 2 < 2 ^ m := by
    have hlt_m : 2 * C + 2 < m := by omega
    exact lt_trans hlt_m m.lt_two_pow_self
  have hbase : C * (J + 1) + 1 ≤ 2 ^ (3 * m) := by
    have hlin : C * (J + 1) + 1 ≤ (2 * C + 2) * J := by nlinarith
    have hmul : (2 * C + 2) * J ≤ 2 ^ m * 2 ^ (2 * m) := by
      rw [← hJ_def]
      exact Nat.mul_le_mul_right J (le_of_lt h2C_lt)
    have hpow : 2 ^ m * 2 ^ (2 * m) = 2 ^ (3 * m) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  calc
    (C * (J + 1) + 1) ^ W ≤ (2 ^ (3 * m)) ^ W := Nat.pow_le_pow_left hbase W
    _ = 2 ^ (3 * m * W) := by rw [← pow_mul]
    _ ≤ 2 ^ (m * m) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h3W : 3 * W ≤ m := by omega
        nlinarith
    _ < 2 ^ J := Nat.pow_lt_pow_right (by norm_num) hm_sq

/-- Odd `P`-smooth integers in `[1, 2^{Cj}]`. -/
def oddSmooth (C j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ (C * j))).filter (supportedOn (oddPrimes C))

lemma one_mem_oddSmooth (C j : ℕ) : 1 ∈ oddSmooth C j := by
  simp only [oddSmooth, Finset.mem_filter, Finset.mem_Icc, supportedOn_iff]
  refine ⟨⟨le_rfl, Nat.one_le_two_pow⟩, zero_lt_one, ?_⟩
  intro q hq hdvd
  exfalso
  exact hq.not_dvd_one hdvd

lemma oddSmooth_card_pos (C j : ℕ) : 0 < (oddSmooth C j).card :=
  Finset.card_pos.2 ⟨1, one_mem_oddSmooth C j⟩

/-- Pigeonhole principle on polynomial growth: there exists `k ≥ 1` with `|H_{k+1}| ≤ 2 |H_k|`. -/
lemma exists_doubling_index {C : ℕ} (hC : 2 ≤ C) :
    ∃ k : ℕ, 1 ≤ k ∧ (oddSmooth C (k + 1)).card ≤ 2 * (oddSmooth C k).card := by
  by_contra hno
  have hstep_all : ∀ k : ℕ, 1 ≤ k → 2 * (oddSmooth C k).card < (oddSmooth C (k + 1)).card := by
    intro k hk
    by_contra hnot
    exact hno ⟨k, hk, Nat.le_of_not_lt hnot⟩
  have hgrow : ∀ t : ℕ, 2 ^ t ≤ (oddSmooth C (t + 1)).card := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero]
      exact oddSmooth_card_pos C 1
    | succ t ih =>
      have hstep := hstep_all (t + 1) (by omega)
      calc
        2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
        _ ≤ 2 * (oddSmooth C (t + 1)).card := Nat.mul_le_mul_left 2 ih
        _ ≤ (oddSmooth C (t + 2)).card := le_of_lt hstep
  obtain ⟨J, _, hlt⟩ := exp_dominates_poly C (oddPrimes C).card hC
  have hpr : ∀ p ∈ oddPrimes C, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hub : (oddSmooth C (J + 1)).card ≤ (C * (J + 1) + 1) ^ (oddPrimes C).card :=
    card_supportedOn_le (oddPrimes C) hpr (2 ^ (C * (J + 1))) (C * (J + 1)) le_rfl
  have hlb := hgrow J
  omega

/-- Bloom's finite generator set `A = {2^{Ck} < a ≤ 2^{C(k+1)} : a is P-smooth}`. -/
def bloomSet (C k : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ (C * k)) (2 ^ (C * (k + 1)))).filter (supportedOn (allPrimes C))

lemma supportedOn_two_pow {C m : ℕ} (hC : 2 ≤ C) :
    supportedOn (allPrimes C) (2 ^ m) := by
  rw [supportedOn_iff]
  refine ⟨by positivity, fun q hq hdvd => ?_⟩
  have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hdvd
  have heq : q = 2 := ((Nat.dvd_prime Nat.prime_two).1 hq2).resolve_left hq.ne_one
  subst heq
  have h4 : 4 ≤ 2 ^ C := by
    have : 2 ^ 2 ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) hC
    simpa using this
  simp only [allPrimes, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩

lemma supportedOn_mul {S : Finset ℕ} {a b : ℕ}
    (ha : supportedOn S a) (hb : supportedOn S b) :
    supportedOn S (a * b) := by
  rw [supportedOn_iff] at ha hb ⊢
  refine ⟨Nat.mul_pos ha.1 hb.1, fun q hq hdvd => ?_⟩
  rcases hq.dvd_mul.1 hdvd with h1 | h2
  · exact ha.2 q hq h1
  · exact hb.2 q hq h2

lemma top_mem_bloomSet {C k : ℕ} (hC : 2 ≤ C) :
    2 ^ (C * (k + 1)) ∈ bloomSet C k := by
  simp only [bloomSet, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, le_rfl⟩, supportedOn_two_pow hC⟩
  apply Nat.pow_lt_pow_right (by norm_num)
  nlinarith

lemma bloomSet_nonempty {C k : ℕ} (hC : 2 ≤ C) : (bloomSet C k).Nonempty :=
  ⟨2 ^ (C * (k + 1)), top_mem_bloomSet hC⟩

lemma zero_not_mem_bloomSet (C k : ℕ) : 0 ∉ bloomSet C k := by
  simp [bloomSet]

lemma one_not_mem_bloomSet {C k : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) : 1 ∉ bloomSet C k := by
  intro h1
  have hgt : 2 ^ (C * k) < 1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1).1
  have hge : 2 ≤ 2 ^ (C * k) := by
    have : 2 ^ 1 ≤ 2 ^ (C * k) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    simpa using this
  omega

lemma bloomSet_max {C k : ℕ} (hC : 2 ≤ C) :
    (bloomSet C k).max = (2 ^ (C * (k + 1)) : WithBot ℕ) := by
  apply le_antisymm
  · rw [Finset.max_le_iff]
    intro a ha
    exact WithBot.coe_le_coe.2 (Finset.mem_Ioc.1 (Finset.mem_filter.1 ha).1).2
  · exact Finset.le_max (top_mem_bloomSet hC)

/-- Every multiple of `bloomSet C k` in `[1, 2^{C(k+1)}]` already lies in `bloomSet C k`. -/
lemma multipleCount_bloomSet_top {C k : ℕ} (_hC : 2 ≤ C) :
    multipleCount (bloomSet C k) (2 ^ (C * (k + 1))) = (bloomSet C k).card := by
  unfold multipleCount
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hb1, hb_top⟩, a, ha, c, rfl⟩
    have ha_mem := Finset.mem_filter.1 ha
    obtain ⟨ha_gt, _⟩ := Finset.mem_Ioc.1 ha_mem.1
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc : c = 0 := by omega
      subst hc
      omega
    have hb_gt : 2 ^ (C * k) < a * c :=
      lt_of_lt_of_le ha_gt (Nat.le_mul_of_pos_right a hc_pos)
    have hc_le : c ≤ 2 ^ C := by
      have hpow : 2 ^ (C * (k + 1)) = 2 ^ (C * k) * 2 ^ C := by
        rw [Nat.mul_succ, pow_add]
      rw [hpow] at hb_top
      have hmul : 2 ^ (C * k) * c < 2 ^ (C * k) * 2 ^ C := by
        calc
          2 ^ (C * k) * c < a * c := Nat.mul_lt_mul_of_pos_right ha_gt hc_pos
          _ ≤ 2 ^ (C * k) * 2 ^ C := hb_top
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
    have hc_supp : supportedOn (allPrimes C) c := by
      rw [supportedOn_iff]
      refine ⟨hc_pos, fun q hq hdvd => ?_⟩
      simp only [allPrimes, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq.two_le, le_trans (Nat.le_of_dvd hc_pos hdvd) hc_le⟩, hq⟩
    simp only [bloomSet, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hb_gt, hb_top⟩, supportedOn_mul ha_mem.2 hc_supp⟩
  · intro hb
    have hb_ioc := Finset.mem_Ioc.1 (Finset.mem_filter.1 hb).1
    have hb1 : 1 ≤ b := le_trans Nat.one_le_two_pow (le_of_lt hb_ioc.1)
    exact ⟨⟨hb1, hb_ioc.2⟩, b, hb, dvd_refl b⟩

/-- Upper bound `|bloomSet C k| ≤ C * |oddSmooth C (k + 1)|`. -/
lemma bloomSet_card_le {C k : ℕ} (hC : 2 ≤ C) :
    (bloomSet C k).card ≤ C * (oddSmooth C (k + 1)).card := by
  let f : ℕ → ℕ × ℕ := fun a => (pVal 2 a % C, pCompl 2 a)
  let target := Finset.range C ×ˢ oddSmooth C (k + 1)
  have hmaps : ∀ a ∈ bloomSet C k, f a ∈ target := by
    intro a ha
    have ha_f := Finset.mem_filter.1 ha
    obtain ⟨_, ha_le⟩ := Finset.mem_Ioc.1 ha_f.1
    obtain ⟨ha_pos, ha_supp⟩ := supportedOn_iff.1 ha_f.2
    obtain ⟨_, hd_pos, hd_ndvd⟩ := pVal_pCompl_spec (le_refl 2) a ha_pos
    simp only [target, f, Finset.mem_product, Finset.mem_range, oddSmooth,
      Finset.mem_filter, Finset.mem_Icc, supportedOn_iff]
    refine ⟨Nat.mod_lt _ (by omega), ⟨⟨by omega, ?_⟩, hd_pos, ?_⟩⟩
    · exact le_trans (Nat.le_of_dvd ha_pos (pCompl_dvd (le_refl 2) ha_pos)) ha_le
    · intro q hq hdvd
      have hq_all := ha_supp q hq (dvd_trans hdvd (pCompl_dvd (le_refl 2) ha_pos))
      rw [allPrimes_eq_insert_two hC] at hq_all
      rcases Finset.mem_insert.1 hq_all with rfl | hq_odd
      · exact False.elim (hd_ndvd hdvd)
      · exact hq_odd
  have hinj : Set.InjOn f ↑(bloomSet C k) := by
    intro a₁ ha₁ a₂ ha₂ hfeq
    have ha₁' : a₁ ∈ bloomSet C k := ha₁
    have ha₂' : a₂ ∈ bloomSet C k := ha₂
    obtain ⟨ha₁_gt, ha₁_le⟩ := Finset.mem_Ioc.1 (Finset.mem_filter.1 ha₁').1
    obtain ⟨ha₂_gt, ha₂_le⟩ := Finset.mem_Ioc.1 (Finset.mem_filter.1 ha₂').1
    have ha₁_pos : 0 < a₁ := lt_trans (by positivity : 0 < 2 ^ (C * k)) ha₁_gt
    have ha₂_pos : 0 < a₂ := lt_trans (by positivity : 0 < 2 ^ (C * k)) ha₂_gt
    have hmod : pVal 2 a₁ % C = pVal 2 a₂ % C := congrArg Prod.fst hfeq
    have hd : pCompl 2 a₁ = pCompl 2 a₂ := congrArg Prod.snd hfeq
    have hm1 := (pVal_pCompl_spec (le_refl 2) a₁ ha₁_pos).1
    have hm2 := (pVal_pCompl_spec (le_refl 2) a₂ ha₂_pos).1
    have hv : pVal 2 a₁ = pVal 2 a₂ := by
      by_contra hne
      have absurd_step : ∀ u₁ u₂ x₁ x₂ d : ℕ,
          2 ^ u₁ * d = x₁ → 2 ^ u₂ * d = x₂ →
          2 ^ (C * k) < x₁ → x₂ ≤ 2 ^ (C * (k + 1)) →
          u₁ % C = u₂ % C → u₁ < u₂ → False := by
        intro u₁ u₂ x₁ x₂ d hx₁ hx₂ hgt hle hmd hlt
        have hdiff : C ≤ u₂ - u₁ := by
          have hd1 : C * (u₁ / C) + u₁ % C = u₁ := Nat.div_add_mod u₁ C
          have hd2 : C * (u₂ / C) + u₂ % C = u₂ := Nat.div_add_mod u₂ C
          have hq_lt : u₁ / C < u₂ / C := by
            by_contra hq_ge
            have hq_le : u₂ / C ≤ u₁ / C := Nat.le_of_not_lt hq_ge
            have hmul_le : C * (u₂ / C) ≤ C * (u₁ / C) := Nat.mul_le_mul_left C hq_le
            omega
          have hq_succ : u₁ / C + 1 ≤ u₂ / C := hq_lt
          have hmul_ge : C * (u₁ / C + 1) ≤ C * (u₂ / C) := Nat.mul_le_mul_left C hq_succ
          have hexp : C * (u₁ / C + 1) = C * (u₁ / C) + C := by ring
          omega
        have hu₂ : u₂ = (u₂ - u₁) + u₁ := by omega
        have hx₂_ge : 2 ^ C * x₁ ≤ x₂ := by
          calc
            2 ^ C * x₁ ≤ 2 ^ (u₂ - u₁) * x₁ :=
                Nat.mul_le_mul_right x₁ (Nat.pow_le_pow_right (by norm_num) hdiff)
            _ = 2 ^ (u₂ - u₁) * (2 ^ u₁ * d) := by rw [hx₁]
            _ = 2 ^ ((u₂ - u₁) + u₁) * d := by rw [pow_add]; ring
            _ = x₂ := by rw [← hu₂, hx₂]
        have htop : 2 ^ C * 2 ^ (C * k) = 2 ^ (C * (k + 1)) := by
          rw [← pow_add]
          congr 1
          ring
        have hcontra : 2 ^ (C * (k + 1)) < x₂ := by
          calc
            2 ^ (C * (k + 1)) = 2 ^ C * 2 ^ (C * k) := htop.symm
            _ < 2 ^ C * x₁ := Nat.mul_lt_mul_of_pos_left hgt (by positivity)
            _ ≤ x₂ := hx₂_ge
        exact Nat.not_le_of_gt hcontra hle
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd_step _ _ a₁ a₂ (pCompl 2 a₁) hm1 (by rwa [← hd] at hm2)
          ha₁_gt ha₂_le hmod hlt
      · exact absurd_step _ _ a₂ a₁ (pCompl 2 a₂) hm2 (by rwa [hd] at hm1)
          ha₂_gt ha₁_le hmod.symm hgt
    rw [← hm1, ← hm2, hv, hd]
  calc
    (bloomSet C k).card ≤ target.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = C * (oddSmooth C (k + 1)).card := by simp [target, Finset.card_product]

/-- Dyadic lift `a(d) = 2^{e(d)} * d ∈ (2^{Ck}, 2^{Ck+1}]` for `d ∈ oddSmooth C k`. -/
noncomputable def dyadicLift (C k d : ℕ) : ℕ :=
  if hd : 1 ≤ d ∧ d ≤ 2 ^ (C * k) then
    have hex : ∃ e : ℕ, 2 ^ (C * k) < 2 ^ e * d := by
      refine ⟨C * k + 1, ?_⟩
      have h1 : 2 ^ (C * k + 1) ≤ 2 ^ (C * k + 1) * d := Nat.le_mul_of_pos_right _ hd.1
      have h2 : 2 ^ (C * k) < 2 ^ (C * k + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact lt_of_lt_of_le h2 h1
    2 ^ (Nat.find hex) * d
  else d

lemma dyadicLift_spec {C k d : ℕ} (hC : 2 ≤ C) (hd : d ∈ oddSmooth C k) :
    ∃ e : ℕ, dyadicLift C k d = 2 ^ e * d ∧
      dyadicLift C k d ∈ bloomSet C k ∧
      dyadicLift C k d ≤ 2 ^ (C * k + 1) := by
  have hdf := Finset.mem_filter.1 hd
  obtain ⟨hd1, hd_le⟩ := Finset.mem_Icc.1 hdf.1
  have hcond : 1 ≤ d ∧ d ≤ 2 ^ (C * k) := ⟨hd1, hd_le⟩
  have hex : ∃ e : ℕ, 2 ^ (C * k) < 2 ^ e * d := by
    refine ⟨C * k + 1, ?_⟩
    have h1 : 2 ^ (C * k + 1) ≤ 2 ^ (C * k + 1) * d := Nat.le_mul_of_pos_right _ hd1
    have h2 : 2 ^ (C * k) < 2 ^ (C * k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le h2 h1
  let e := Nat.find hex
  have he_gt : 2 ^ (C * k) < 2 ^ e * d := Nat.find_spec hex
  have he_pos : 1 ≤ e := by
    by_contra he0
    have hz : e = 0 := by omega
    rw [hz, pow_zero, one_mul] at he_gt
    exact Nat.not_le_of_gt he_gt hd_le
  have he_prev : 2 ^ (e - 1) * d ≤ 2 ^ (C * k) := by
    by_contra hgt
    exact Nat.find_min hex (by omega : e - 1 < e) (Nat.lt_of_not_le hgt)
  have he_le : 2 ^ e * d ≤ 2 ^ (C * k + 1) := by
    calc
      2 ^ e * d = 2 * (2 ^ (e - 1) * d) := by
          conv_lhs => rw [← Nat.sub_add_cancel he_pos, pow_succ']
          ring
      _ ≤ 2 * 2 ^ (C * k) := Nat.mul_le_mul_left 2 he_prev
      _ = 2 ^ (C * k + 1) := by rw [← pow_succ']
  have hlift : dyadicLift C k d = 2 ^ e * d := by
    unfold dyadicLift
    simp [hcond, e]
  have hd_all : supportedOn (allPrimes C) d := by
    obtain ⟨hd_pos, hd_supp⟩ := supportedOn_iff.1 hdf.2
    rw [supportedOn_iff]
    refine ⟨hd_pos, fun q hq hdvd => ?_⟩
    rw [allPrimes_eq_insert_two hC]
    exact Finset.mem_insert_of_mem (hd_supp q hq hdvd)
  have hlift_supp : supportedOn (allPrimes C) (2 ^ e * d) :=
    supportedOn_mul (supportedOn_two_pow hC) hd_all
  have htop_le : 2 ^ (C * k + 1) ≤ 2 ^ (C * (k + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨e, hlift, ?_, by rwa [hlift]⟩
  rw [hlift]
  simp only [bloomSet, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨he_gt, le_trans he_le htop_le⟩, hlift_supp⟩

lemma supportedOn_coprime_of_coprime_primorial {C a r : ℕ}
    (ha : supportedOn (allPrimes C) a) (hr : (primorial C).Coprime r) :
    a.Coprime r := by
  rw [Nat.Coprime]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a r)
  have hpr : p ∣ r := dvd_trans hpd (Nat.gcd_dvd_right a r)
  obtain ⟨_, ha_supp⟩ := supportedOn_iff.1 ha
  have hp_mem : p ∈ allPrimes C := ha_supp p hp hpa
  have hp_dvd_Q : p ∣ primorial C := Finset.dvd_prod_of_mem _ hp_mem
  have hp_dvd_gcd : p ∣ (primorial C).gcd r := Nat.dvd_gcd hp_dvd_Q hpr
  rw [hr.gcd_eq_one] at hp_dvd_gcd
  exact hp.not_dvd_one hp_dvd_gcd

lemma odd_of_mem_oddSmooth {C k d : ℕ} (hd : d ∈ oddSmooth C k) :
    Nat.Coprime 2 d := by
  obtain ⟨_, hd_supp⟩ := supportedOn_iff.1 (Finset.mem_filter.1 hd).2
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro h2dvd
  exact two_not_mem_oddPrimes C (hd_supp 2 Nat.prime_two h2dvd)

/-- Lower bound `|H_k| * φ(Q(C)) ≤ F_A(2^{Ck+1} * Q(C))`. -/
lemma totient_mul_oddSmooth_le_multipleCount {C k : ℕ} (hC : 2 ≤ C) :
    (oddSmooth C k).card * (primorial C).totient ≤
      multipleCount (bloomSet C k) (2 ^ (C * k + 1) * primorial C) := by
  classical
  let Q := primorial C
  let copSet : Finset ℕ := (Finset.range Q).filter Q.Coprime
  have hcop_card : copSet.card = Q.totient := rfl
  let src := oddSmooth C k ×ˢ copSet
  let dst := (Finset.Icc 1 (2 ^ (C * k + 1) * Q)).filter (fun m => ∃ a ∈ bloomSet C k, a ∣ m)
  let g : ℕ × ℕ → ℕ := fun p => dyadicLift C k p.1 * p.2
  have hmaps : ∀ p ∈ src, g p ∈ dst := by
    rintro ⟨d, r⟩ hp
    simp only [src, Finset.mem_product] at hp
    rcases hp with ⟨hd, hr⟩
    obtain ⟨hr_lt, hr_cop⟩ := Finset.mem_filter.1 hr
    rw [Finset.mem_range] at hr_lt
    have hr_pos : 0 < r := by
      by_contra hr0
      have hz : r = 0 := by omega
      subst hz
      rw [Nat.coprime_zero_right] at hr_cop
      have hQ_gt : 2 ^ C < Q := two_pow_lt_primorial hC
      have h4 : 4 ≤ 2 ^ C := by
        have : 2 ^ 2 ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) hC
        simpa using this
      omega
    obtain ⟨_, _, hlift_mem, hlift_le⟩ := dyadicLift_spec hC hd
    have hlift_pos : 0 < dyadicLift C k d :=
      (supportedOn_iff.1 (Finset.mem_filter.1 hlift_mem).2).1
    simp only [dst, g, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
      dyadicLift C k d, hlift_mem, ⟨r, rfl⟩⟩
    exact Nat.mul_le_mul hlift_le (by omega)
  have hinj : Set.InjOn g ↑src := by
    rintro ⟨d₁, r₁⟩ hp₁ ⟨d₂, r₂⟩ hp₂ hgeq
    have hp₁' : (d₁, r₁) ∈ src := hp₁
    have hp₂' : (d₂, r₂) ∈ src := hp₂
    obtain ⟨hd₁_mem, hr₁_mem⟩ := Finset.mem_product.1 hp₁'
    obtain ⟨hd₂_mem, hr₂_mem⟩ := Finset.mem_product.1 hp₂'
    simp only [g] at hgeq
    obtain ⟨e₁, heq₁, hmem₁, _⟩ := dyadicLift_spec hC hd₁_mem
    obtain ⟨e₂, heq₂, hmem₂, _⟩ := dyadicLift_spec hC hd₂_mem
    have hcop_Q₁ : Q.Coprime r₁ := (Finset.mem_filter.1 hr₁_mem).2
    have hcop_Q₂ : Q.Coprime r₂ := (Finset.mem_filter.1 hr₂_mem).2
    have hr₁_pos : 0 < r₁ := by
      by_contra h0
      have hz : r₁ = 0 := by omega
      subst hz
      rw [Nat.coprime_zero_right] at hcop_Q₁
      have hQ_gt : 2 ^ C < Q := two_pow_lt_primorial hC
      have h4 : 4 ≤ 2 ^ C := by
        have : 2 ^ 2 ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) hC
        simpa using this
      omega
    have ha₁_supp := (Finset.mem_filter.1 hmem₁).2
    have ha₂_supp := (Finset.mem_filter.1 hmem₂).2
    have hcop_a₁_r₂ : (dyadicLift C k d₁).Coprime r₂ :=
      supportedOn_coprime_of_coprime_primorial ha₁_supp hcop_Q₂
    have hcop_a₂_r₁ : (dyadicLift C k d₂).Coprime r₁ :=
      supportedOn_coprime_of_coprime_primorial ha₂_supp hcop_Q₁
    have hr₁_dvd_r₂ : r₁ ∣ r₂ :=
      hcop_a₂_r₁.symm.dvd_of_dvd_mul_left ⟨dyadicLift C k d₁, by linarith⟩
    have hr₂_dvd_r₁ : r₂ ∣ r₁ :=
      hcop_a₁_r₂.symm.dvd_of_dvd_mul_left ⟨dyadicLift C k d₂, by linarith⟩
    have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hr₁_dvd_r₂ hr₂_dvd_r₁
    subst hr_eq
    have ha_eq : dyadicLift C k d₁ = dyadicLift C k d₂ :=
      Nat.eq_of_mul_eq_mul_right hr₁_pos hgeq
    rw [heq₁, heq₂] at ha_eq
    have h2e₁_d₂ : Nat.Coprime (2 ^ e₁) d₂ := (odd_of_mem_oddSmooth hd₂_mem).pow_left e₁
    have h2e₂_d₁ : Nat.Coprime (2 ^ e₂) d₁ := (odd_of_mem_oddSmooth hd₁_mem).pow_left e₂
    have hd₁_dvd : d₁ ∣ d₂ := h2e₂_d₁.symm.dvd_of_dvd_mul_left ⟨2 ^ e₁, by linarith⟩
    have hd₂_dvd : d₂ ∣ d₁ := h2e₁_d₂.symm.dvd_of_dvd_mul_left ⟨2 ^ e₂, by linarith⟩
    have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd₁_dvd hd₂_dvd
    exact Prod.ext hd_eq rfl
  calc
    (oddSmooth C k).card * Q.totient = src.card := by
        simp [src, Finset.card_product, hcop_card]
    _ ≤ dst.card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = multipleCount (bloomSet C k) (2 ^ (C * k + 1) * Q) := rfl

/-- Elementary choice of `C ≥ 2` such that `64 * N^2 * C^2 < 2^C`. -/
lemma exists_scale_param (N : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ 64 * N ^ 2 * C ^ 2 < 2 ^ C := by
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = 32 * N + 33 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 4 * m0 := ⟨_, rfl⟩
  have hm0_pos : 1 ≤ m0 := by omega
  have hC2 : 2 ≤ C := by omega
  refine ⟨C, hC2, ?_⟩
  have hm0_sq : m0 * m0 < 2 ^ (2 * m0) := sq_lt_four_pow m0 hm0_pos
  have hm0_4 : (m0 * m0) * (m0 * m0) < 2 ^ (2 * m0) * 2 ^ (2 * m0) :=
    Nat.mul_lt_mul'' hm0_sq hm0_sq
  have hpow4 : 2 ^ (2 * m0) * 2 ^ (2 * m0) = 2 ^ C := by
    rw [← pow_add]
    congr 1
    omega
  have hpoly : 64 * N ^ 2 * C ^ 2 < (m0 * m0) * (m0 * m0) := by
    have h32 : 1024 * N ^ 2 < m0 * m0 := by nlinarith
    have hC_eq : 64 * N ^ 2 * C ^ 2 = (1024 * N ^ 2) * (m0 * m0) := by
      rw [hC]
      ring
    have hm0_sq_pos : 0 < m0 * m0 := Nat.mul_pos (by omega) (by omega)
    rw [hC_eq]
    exact Nat.mul_lt_mul_of_pos_right h32 hm0_sq_pos
  exact lt_of_lt_of_le (lt_trans hpoly hm0_4) (le_of_eq hpow4)

/-- Parameterized density-ratio jump at scale `(C, k)` once `64 * N^2 * C^2 < 2^C`. -/
lemma density_ratio_exceeds_nat {N C k : ℕ} (hC2 : 2 ≤ C) (hk1 : 1 ≤ k)
    (hdouble : (oddSmooth C (k + 1)).card ≤ 2 * (oddSmooth C k).card)
    (hgrowth : 64 * N ^ 2 * C ^ 2 < 2 ^ C) :
    ∃ (A : Finset ℕ) (n m : ℕ),
      A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      n < m ∧ A.max = (n : WithBot ℕ) ∧
      0 < multipleDensity A n ∧
      (N : ℚ) * multipleDensity A n < multipleDensity A m := by
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = primorial C := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 ^ (C * (k + 1)) := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = 2 ^ (C * k + 1) * Q := ⟨_, rfl⟩
  let A := bloomSet C k
  have hQ_gt : 2 ^ C < Q := by rw [hQ_def]; exact two_pow_lt_primorial hC2
  have hn_split : n = 2 ^ C * 2 ^ (C * k) := by
    rw [hn_def, ← pow_add]
    congr 1
    ring
  have hm_split : m = 2 * 2 ^ (C * k) * Q := by
    rw [hm_def, pow_succ']
  have hnm : n < m := by
    have h2Q : 2 ^ C < 2 * Q := by omega
    calc
      n = 2 ^ C * 2 ^ (C * k) := hn_split
      _ < (2 * Q) * 2 ^ (C * k) := Nat.mul_lt_mul_of_pos_right h2Q (by positivity)
      _ = m := by rw [hm_split]; ring
  have hFn_eq : multipleCount A n = A.card := by
    rw [hn_def]
    exact multipleCount_bloomSet_top hC2
  have hFn_pos : 0 < multipleCount A n := by
    rw [hFn_eq]
    exact Finset.card_pos.2 (bloomSet_nonempty hC2)
  have hFn_le : multipleCount A n ≤ 2 * C * (oddSmooth C k).card := by
    rw [hFn_eq]
    calc
      A.card ≤ C * (oddSmooth C (k + 1)).card := bloomSet_card_le hC2
      _ ≤ C * (2 * (oddSmooth C k).card) := Nat.mul_le_mul_left C hdouble
      _ = 2 * C * (oddSmooth C k).card := by ring
  have hFm_ge : (oddSmooth C k).card * Q.totient ≤ multipleCount A m := by
    rw [hm_def, hQ_def]
    exact totient_mul_oddSmooth_le_multipleCount hC2
  have hkey_nat : 4 * N * C * Q < 2 ^ C * Q.totient := by
    have htot_sq : Q ^ 2 ≤ 4 * 2 ^ C * Q.totient ^ 2 := by
      rw [hQ_def]
      exact primorial_sq_le_four_two_pow_totient_sq hC2
    have hQ_pos : 0 < Q := lt_trans (by positivity) hQ_gt
    have htot_pos : 0 < Q.totient := Nat.totient_pos.2 hQ_pos
    have htot_sq_pos : 0 < Q.totient ^ 2 := pow_pos htot_pos 2
    have h2C_pos : 0 < 2 ^ C := by positivity
    have hsq_lt : (4 * N * C * Q) ^ 2 < (2 ^ C * Q.totient) ^ 2 := by
      calc
        (4 * N * C * Q) ^ 2 = 16 * N ^ 2 * C ^ 2 * Q ^ 2 := by ring
        _ ≤ 16 * N ^ 2 * C ^ 2 * (4 * 2 ^ C * Q.totient ^ 2) :=
            Nat.mul_le_mul_left _ htot_sq
        _ = (64 * N ^ 2 * C ^ 2) * (2 ^ C * Q.totient ^ 2) := by ring
        _ < 2 ^ C * (2 ^ C * Q.totient ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hgrowth (Nat.mul_pos h2C_pos htot_sq_pos)
        _ = (2 ^ C * Q.totient) ^ 2 := by ring
    by_contra hge
    have hle : 2 ^ C * Q.totient ≤ 4 * N * C * Q := Nat.le_of_not_lt hge
    have hsq_ge : (2 ^ C * Q.totient) ^ 2 ≤ (4 * N * C * Q) ^ 2 := Nat.pow_le_pow_left hle 2
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hsq_lt hsq_ge)
  have hcross_nat : N * multipleCount A n * m < multipleCount A m * n := by
    set h := (oddSmooth C k).card
    have hh_pos : 0 < h := oddSmooth_card_pos C k
    have h2Ck_pos : 0 < 2 ^ (C * k) := by positivity
    calc
      N * multipleCount A n * m ≤ N * (2 * C * h) * (2 * 2 ^ (C * k) * Q) := by
          rw [hm_split]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N hFn_le)
      _ = (4 * N * C * Q) * (h * 2 ^ (C * k)) := by ring
      _ < (2 ^ C * Q.totient) * (h * 2 ^ (C * k)) :=
          Nat.mul_lt_mul_of_pos_right hkey_nat (Nat.mul_pos hh_pos h2Ck_pos)
      _ = (h * Q.totient) * n := by rw [hn_split]; ring
      _ ≤ multipleCount A m * n := Nat.mul_le_mul_right n hFm_ge
  have hn_pos : 0 < n := by rw [hn_def]; positivity
  have hm_pos : 0 < m := lt_trans hn_pos hnm
  have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  have hdens_n_pos : 0 < multipleDensity A n := by
    unfold multipleDensity
    have hnum_q : (0 : ℚ) < (multipleCount A n : ℚ) := by exact_mod_cast hFn_pos
    exact div_pos hnum_q hn_q
  have hN_dens : (N : ℚ) * multipleDensity A n < multipleDensity A m := by
    unfold multipleDensity
    rw [mul_div_assoc', div_lt_div_iff₀ hn_q hm_q]
    have hq : ((N * multipleCount A n * m : ℕ) : ℚ) < ((multipleCount A m * n : ℕ) : ℚ) := by
      exact_mod_cast hcross_nat
    push_cast at hq
    linarith
  have hmax : A.max = (n : WithBot ℕ) := by
    rw [hn_def]
    exact bloomSet_max hC2
  exact ⟨A, n, m, bloomSet_nonempty hC2, zero_not_mem_bloomSet C k,
    one_not_mem_bloomSet hC2 hk1, hnm, hmax, hdens_n_pos, hN_dens⟩

/-- **Thomas F. Bloom's Unbounded Density-Ratio Theorem** (13 Dec 2026, `erdosproblems.com/488`):
Complete resolution of JSP-000395. For every rational threshold `X`, there exist a finite
nonempty integer set `A` (`0 ∉ A`, `1 ∉ A`) and interval endpoints `m > n = max A`
such that `X * m_A(n) < m_A(m)` (equivalently `X < m_A(m) / m_A(n)`). -/
theorem bloom_unbounded_density_ratio (X : ℚ) :
    ∃ (A : Finset ℕ) (n m : ℕ),
      A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      n < m ∧ A.max = (n : WithBot ℕ) ∧
      0 < multipleDensity A n ∧
      X * multipleDensity A n < multipleDensity A m := by
  let N : ℕ := X.num.natAbs + 1
  have hXN : X < (N : ℚ) := rat_lt_natAbs_num_succ X
  obtain ⟨C, hC2, hgrowth⟩ := exists_scale_param N
  obtain ⟨k, hk1, hdouble⟩ := exists_doubling_index hC2
  obtain ⟨A, n, m, hne, h0, h1, hnm, hmax, hdens_pos, hN_dens⟩ :=
    density_ratio_exceeds_nat hC2 hk1 hdouble hgrowth
  refine ⟨A, n, m, hne, h0, h1, hnm, hmax, hdens_pos, ?_⟩
  exact lt_trans (mul_lt_mul_of_pos_right hXN hdens_pos) hN_dens

/-- Quotient formulation of Bloom's theorem: the interval density ratio `m_A(m) / m_A(n)`
for `m > n ≥ max A` is unbounded above over finite nonempty sets `A ⊂ ℕ \ {0, 1}`. -/
theorem bloom_unbounded_density_quotient (X : ℚ) :
    ∃ (A : Finset ℕ) (n m : ℕ),
      A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      n < m ∧ A.max = (n : WithBot ℕ) ∧
      0 < multipleDensity A n ∧
      X < multipleDensity A m / multipleDensity A n := by
  obtain ⟨A, n, m, hne, h0, h1, hnm, hmax, hpos, hmul⟩ := bloom_unbounded_density_ratio X
  exact ⟨A, n, m, hne, h0, h1, hnm, hmax, hpos, (lt_div_iff₀ hpos).2 hmul⟩

/-- Direct refutation of `Erdos488.Erdos488Prop` (`FormalConjectures/ErdosProblems/488.lean`). -/
theorem not_erdos_488 : ¬ Erdos488.Erdos488Prop := by
  intro hErdos
  obtain ⟨A, n, m, hne, h0, h1, hnm, hmax, _, hgt⟩ := bloom_unbounded_density_ratio 2
  have hmax_le : A.max ≤ (n : WithBot ℕ) := le_of_eq hmax
  have hclaim : (multipleCount A m : ℚ) / (m : ℚ) < 2 * (multipleCount A n : ℚ) / (n : ℚ) := by
    have hraw := hErdos A hne h0 h1 n m hnm hmax_le
    simpa only [multipleCount_eq_classical_card] using hraw
  unfold multipleDensity at hgt
  rw [mul_div_assoc'] at hgt
  linarith

end JSP395
