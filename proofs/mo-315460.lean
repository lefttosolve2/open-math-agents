import OMAStatements.S_mo_315460
import Mathlib

namespace Disproof_mo_315460

open OMA.S_mo_315460 CategoryTheory CategoryTheory.Limits
open scoped Classical ModuleCat.Algebra

noncomputable section

/-! ### Section 1: Left Noetherianness of `U(g)` and Abelianness of `O^{p_I}` -/

section FilteredNoetherian

private def algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) :
    ℕ → Submodule ℂ A
  | 0 => Submodule.span ℂ {(1 : A)}
  | n + 1 => algFilt e n ⊔
      Submodule.span ℂ {u : A | ∃ (j : Fin d) (v : A), v ∈ algFilt e n ∧ u = e j * v}

private lemma algFilt_le_succ {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) (n : ℕ) :
    algFilt e n ≤ algFilt e (n + 1) :=
  le_sup_left

private lemma algFilt_mono {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) :
    Monotone (algFilt e) :=
  monotone_nat_of_le_succ (algFilt_le_succ e)

private lemma one_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) (n : ℕ) :
    (1 : A) ∈ algFilt e n :=
  algFilt_mono e (Nat.zero_le n) (Submodule.subset_span rfl)

private lemma gen_mul_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (j : Fin d) {n : ℕ} {v : A} (hv : v ∈ algFilt e n) :
    e j * v ∈ algFilt e (n + 1) :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨j, v, hv, rfl⟩)

private lemma gen_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (j : Fin d) : e j ∈ algFilt e 1 := by
  simpa only [mul_one] using gen_mul_mem_algFilt e j (one_mem_algFilt e 0)

private lemma algFilt_mul {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) :
    ∀ {p q : ℕ} {u v : A}, u ∈ algFilt e p → v ∈ algFilt e q → u * v ∈ algFilt e (p + q)
  | 0, _, u, v, hu, hv => by
      rw [zero_add]
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [add_mul]; exact add_mem hx hy)
        (fun c x _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hu
      rintro _ rfl; rwa [one_mul]
  | p + 1, q, u, v, hu, hv => by
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [add_mul]
      refine add_mem (algFilt_mono e (by omega) (algFilt_mul e hu₁ hv)) ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [add_mul]; exact add_mem hx hy)
        (fun c x _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hu₂
      rintro _ ⟨j, w, hw, rfl⟩
      rw [mul_assoc, Nat.succ_add]
      exact gen_mul_mem_algFilt e j (algFilt_mul e hw hv)

private lemma gen_comm_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1) (i : Fin d) :
    ∀ {q : ℕ} {v : A}, v ∈ algFilt e q → e i * v - v * e i ∈ algFilt e q
  | 0, v, hv => by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by
          have : e i * (x + y) - (x + y) * e i = (e i * x - x * e i) + (e i * y - y * e i) := by
            noncomm_ring
          rw [this]; exact add_mem hx hy)
        (fun c x _ hx => by
          have : e i * (c • x) - (c • x) * e i = c • (e i * x - x * e i) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          rw [this]; exact Submodule.smul_mem _ c hx) hv
      rintro _ rfl; simp
  | q + 1, v, hv => by
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      have hadd : e i * (v₁ + v₂) - (v₁ + v₂) * e i =
          (e i * v₁ - v₁ * e i) + (e i * v₂ - v₂ * e i) := by noncomm_ring
      rw [hadd]
      refine add_mem (algFilt_le_succ e q (gen_comm_algFilt e hcomm i hv₁)) ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by
          have : e i * (x + y) - (x + y) * e i = (e i * x - x * e i) + (e i * y - y * e i) := by
            noncomm_ring
          rw [this]; exact add_mem hx hy)
        (fun c x _ hx => by
          have : e i * (c • x) - (c • x) * e i = c • (e i * x - x * e i) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          rw [this]; exact Submodule.smul_mem _ c hx) hv₂
      rintro _ ⟨j, w, hw, rfl⟩
      have hleib : e i * (e j * w) - (e j * w) * e i =
          (e i * e j - e j * e i) * w + e j * (e i * w - w * e i) := by noncomm_ring
      rw [hleib]
      refine add_mem ?_ (gen_mul_mem_algFilt e j (gen_comm_algFilt e hcomm i hw))
      simpa only [Nat.add_comm 1 q] using algFilt_mul e (hcomm i j) hw

private def mdeg {d : ℕ} (α : Fin d →₀ ℕ) : ℕ :=
  α.sum fun _ k => k

private lemma mdeg_add {d : ℕ} (α β : Fin d →₀ ℕ) : mdeg (α + β) = mdeg α + mdeg β :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma mdeg_single {d : ℕ} (i : Fin d) (k : ℕ) : mdeg (Finsupp.single i k) = k :=
  Finsupp.sum_single_index rfl

private def ordProd {A : Type} [Ring A] {d : ℕ} (e : Fin d → A) (α : Fin d → ℕ) : ℕ → A
  | 0 => 1
  | k + 1 =>
      if hk : k < d then ordProd e α k * (e ⟨k, hk⟩) ^ (α ⟨k, hk⟩)
      else ordProd e α k

private def ordMon {A : Type} [Ring A] {d : ℕ} (e : Fin d → A) (α : Fin d →₀ ℕ) : A :=
  ordProd e α d

private def prefDeg {d : ℕ} (α : Fin d → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if hk : k < d then prefDeg α k + α ⟨k, hk⟩ else prefDeg α k

private lemma prefDeg_eq_mdeg {d : ℕ} (α : Fin d →₀ ℕ) : prefDeg α d = mdeg α := by
  have hstep : ∀ k : ℕ, k ≤ d →
      prefDeg α k = ∑ j : Fin d, if (j : ℕ) < k then α j else 0 := by
    intro k hk
    induction k with
    | zero => simp [prefDeg]
    | succ k ih =>
        have hlt : k < d := hk
        simp only [prefDeg, dif_pos hlt, ih (Nat.le_of_lt hlt)]
        have hsplit : ∀ j : Fin d,
            (if (j : ℕ) < k + 1 then α j else 0) =
              (if (j : ℕ) < k then α j else 0) + (if j = ⟨k, hlt⟩ then α j else 0) := fun j => by
          by_cases h1 : (j : ℕ) < k
          · have h2 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
            have h3 : j ≠ ⟨k, hlt⟩ := fun h => by subst h; exact Nat.lt_irrefl _ h1
            simp [h1, h2, h3]
          · by_cases h3 : j = ⟨k, hlt⟩
            · subst h3; simp
            · have hne : (j : ℕ) ≠ k := fun h => h3 (Fin.ext h)
              have h2 : ¬ (j : ℕ) < k + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hstep d le_rfl, mdeg, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Fin.is_lt, if_true]

private lemma pow_gen_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (j : Fin d) : ∀ m : ℕ, (e j) ^ m ∈ algFilt e m
  | 0 => by rw [pow_zero]; exact one_mem_algFilt e 0
  | m + 1 => by rw [pow_succ']; exact gen_mul_mem_algFilt e j (pow_gen_mem_algFilt e j m)

private lemma ordProd_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (α : Fin d → ℕ) : ∀ k : ℕ, ordProd e α k ∈ algFilt e (prefDeg α k)
  | 0 => one_mem_algFilt e 0
  | k + 1 => by
      by_cases hk : k < d
      · simp only [ordProd, prefDeg, dif_pos hk]
        exact algFilt_mul e (ordProd_mem_algFilt e α k) (pow_gen_mem_algFilt e ⟨k, hk⟩ _)
      · simp only [ordProd, prefDeg, dif_neg hk]
        exact ordProd_mem_algFilt e α k

private lemma ordMon_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (α : Fin d →₀ ℕ) : ordMon e α ∈ algFilt e (mdeg α) :=
  prefDeg_eq_mdeg α ▸ ordProd_mem_algFilt e α d

private lemma gen_mul_ordMon_sub {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1)
    (i : Fin d) (α : Fin d →₀ ℕ) :
    e i * ordMon e α - ordMon e (α + Finsupp.single i 1) ∈ algFilt e (mdeg α) := by
  set α' : Fin d →₀ ℕ := α + Finsupp.single i 1 with hα'
  have hrec : ∀ k : ℕ, k ≤ d →
      e i * ordProd e α k -
        (if (i : ℕ) < k then ordProd e α' k else ordProd e α k * e i) ∈
        algFilt e (prefDeg α k) := by
    intro k hk
    induction k with
    | zero => simp [ordProd, prefDeg]
    | succ k ih =>
        have hlt : k < d := hk
        have ih' := ih (Nat.le_of_lt hlt)
        simp only [ordProd, prefDeg, dif_pos hlt]
        set j : Fin d := ⟨k, hlt⟩
        set P := ordProd e α k
        by_cases hik : (i : ℕ) < k
        · have hik1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hik
          have hij : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hik
          have hα'j : α' j = α j := by
            simp [hα', Finsupp.single_eq_of_ne hij]
          rw [if_pos hik] at ih'
          simp only [if_pos hik1, hα'j]
          have : e i * (P * e j ^ α j) - ordProd e α' k * e j ^ α j =
              (e i * P - ordProd e α' k) * e j ^ α j := by noncomm_ring
          rw [this]
          exact algFilt_mul e ih' (pow_gen_mem_algFilt e j (α j))
        · rw [if_neg hik] at ih'
          by_cases heq : (i : ℕ) = k
          · have hij : j = i := Fin.ext heq.symm
            have hik1 : (i : ℕ) < k + 1 := by omega
            have hα'i : α' i = α i + 1 := by simp [hα']
            have hsame : ordProd e α' k = P := by
              clear ih ih'
              have : ∀ m : ℕ, m ≤ k → ordProd e α' m = ordProd e α m := by
                intro m hm; induction m with
                | zero => rfl
                | succ m ihm =>
                    have hmd : m < d := by omega
                    have hne : (⟨m, hmd⟩ : Fin d) ≠ i := fun h => by
                      have : m = (i : ℕ) := congr_arg Fin.val h; omega
                    have hα'm : α' ⟨m, hmd⟩ = α ⟨m, hmd⟩ := by
                      simp [hα', Finsupp.single_eq_of_ne hne]
                    simp only [ordProd, dif_pos hmd, ihm (Nat.le_of_lt hm), hα'm]
              exact this k le_rfl
            simp only [if_pos hik1, hsame, hij, hα'i, pow_succ']
            have : e i * (P * e i ^ α i) - P * (e i * e i ^ α i) =
                (e i * P - P * e i) * e i ^ α i := by noncomm_ring
            rw [this]
            exact algFilt_mul e ih' (pow_gen_mem_algFilt e i (α i))
          · have hik1 : ¬ (i : ℕ) < k + 1 := by omega
            simp only [if_neg hik1]
            have : e i * (P * e j ^ α j) - P * e j ^ α j * e i =
                (e i * P - P * e i) * e j ^ α j +
                P * (e i * e j ^ α j - e j ^ α j * e i) := by noncomm_ring
            rw [this]
            exact add_mem
              (algFilt_mul e ih' (pow_gen_mem_algFilt e j (α j)))
              (algFilt_mul e (ordProd_mem_algFilt e α k)
                (gen_comm_algFilt e hcomm i (pow_gen_mem_algFilt e j (α j))))
  have hd := hrec d le_rfl
  simp only [Fin.is_lt, if_true, prefDeg_eq_mdeg] at hd
  exact hd

private lemma ordMon_zero {A : Type} [Ring A] {d : ℕ} (e : Fin d → A) : ordMon e 0 = 1 := by
  have : ∀ k : ℕ, ordProd e (0 : Fin d →₀ ℕ) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        by_cases hk : k < d
        · rw [ordProd, dif_pos hk, ih]; simp
        · simp only [ordProd, dif_neg hk, ih]
  exact this d

private lemma ordMon_mul_sub {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1) :
    ∀ (n : ℕ) (α β : Fin d →₀ ℕ), mdeg α = n →
      (n = 0 → ordMon e α * ordMon e β = ordMon e (α + β)) ∧
      (∀ m, n = m + 1 →
        ordMon e α * ordMon e β - ordMon e (α + β) ∈ algFilt e (m + mdeg β))
  | 0, α, β, h0 => by
      have hα0 : α = 0 := by
        ext j
        have hsum : ∑ i : Fin d, α i = 0 := by
          rwa [mdeg, Finsupp.sum_fintype _ _ (fun _ => rfl)] at h0
        exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le)
      subst hα0
      exact ⟨fun _ => by rw [ordMon_zero, one_mul, zero_add], fun m hm => by omega⟩
  | n + 1, α, β, hn => by
      refine ⟨fun h => by omega, fun m hm => ?_⟩
      have hmn : m = n := Nat.succ.inj hm.symm
      subst hmn
      have hne : ∃ i : Fin d, 0 < α i := by
        by_contra hall; push Not at hall
        have hsum : mdeg α = 0 := by
          rw [mdeg, Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i, hi⟩ := hne
      let α' : Fin d →₀ ℕ := α - Finsupp.single i 1
      have hα_eq : α' + Finsupp.single i 1 = α := by
        ext j; by_cases hj : j = i
        · subst hj; simp [α']; omega
        · simp [α', Finsupp.single_eq_of_ne hj]
      have hdeg' : mdeg α' = m := by
        have := congr_arg mdeg hα_eq
        rw [mdeg_add, mdeg_single, hn] at this; omega
      have h1 : ordMon e α - e i * ordMon e α' ∈ algFilt e m := by
        have h := Submodule.neg_mem _ (gen_mul_ordMon_sub e hcomm i α')
        rwa [neg_sub, hα_eq, hdeg'] at h
      have h2 : e i * (ordMon e α' * ordMon e β - ordMon e (α' + β)) ∈ algFilt e (m + mdeg β) := by
        rcases m with _ | n'
        · have heq := (ordMon_mul_sub e hcomm 0 α' β hdeg').1 rfl
          rw [heq, sub_self, mul_zero]; exact zero_mem _
        · have hsub := (ordMon_mul_sub e hcomm (n' + 1) α' β hdeg').2 n' rfl
          simpa only [Nat.succ_add] using gen_mul_mem_algFilt e i hsub
      have h3 : e i * ordMon e (α' + β) - ordMon e (α + β) ∈ algFilt e (m + mdeg β) := by
        have heq2 : α' + β + Finsupp.single i 1 = α + β := by rw [add_right_comm, hα_eq]
        have h := gen_mul_ordMon_sub e hcomm i (α' + β)
        rwa [heq2, mdeg_add, hdeg'] at h
      have hsplit : ordMon e α * ordMon e β - ordMon e (α + β) =
          (ordMon e α - e i * ordMon e α') * ordMon e β +
          e i * (ordMon e α' * ordMon e β - ordMon e (α' + β)) +
          (e i * ordMon e (α' + β) - ordMon e (α + β)) := by noncomm_ring
      rw [hsplit]
      exact add_mem (add_mem (algFilt_mul e h1 (ordMon_mem_algFilt e β)) h2) h3

private def symLift {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A) (n : ℕ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] A where
  toFun p := ∑ α ∈ p.support, if mdeg α = n then MvPolynomial.coeff α p • ordMon e α else 0
  map_add' p q := by
    let S := p.support ∪ q.support
    have hsub : ∀ r : MvPolynomial (Fin d) ℂ, r.support ⊆ S →
        (∑ α ∈ r.support, if mdeg α = n then MvPolynomial.coeff α r • ordMon e α else 0) =
        (∑ α ∈ S, if mdeg α = n then MvPolynomial.coeff α r • ordMon e α else 0) := fun r hr =>
      Finset.sum_subset hr fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul, ite_self]
    rw [hsub p Finset.subset_union_left, hsub q Finset.subset_union_right,
      hsub (p + q) MvPolynomial.support_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : mdeg α = n <;> simp [h, add_smul]
  map_smul' c p := by
    dsimp only [RingHom.id_apply]
    have hsub : (c • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul, ite_self]), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : mdeg α = n <;> simp [h, MvPolynomial.coeff_smul, mul_smul]

private lemma symLift_monomial {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (n : ℕ) (α : Fin d →₀ ℕ) (c : ℂ) :
    symLift e n (MvPolynomial.monomial α c) = if mdeg α = n then c • ordMon e α else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [symLift]
  · change ∑ β ∈ (MvPolynomial.monomial α c).support, _ = _
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma symLift_mem_algFilt {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (n : ℕ) (p : MvPolynomial (Fin d) ℂ) : symLift e n p ∈ algFilt e n := by
  refine Submodule.sum_mem _ fun α _ => ?_
  by_cases h : mdeg α = n
  · rw [if_pos h]; exact Submodule.smul_mem _ _ (h ▸ ordMon_mem_algFilt e α)
  · rw [if_neg h]; exact zero_mem _

private lemma algFilt_decomp {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1) (n : ℕ) :
    ∀ {u : A}, u ∈ algFilt e n →
      match n with
      | 0 => ∃ p : MvPolynomial (Fin d) ℂ, u = symLift e 0 p
      | m + 1 => ∃ (p : MvPolynomial (Fin d) ℂ) (r : A),
          r ∈ algFilt e m ∧ u = symLift e (m + 1) p + r := by
  induction n with
  | zero =>
      intro u hu
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun x y _ _ ⟨px, hpx⟩ ⟨py, hpy⟩ => ⟨px + py, by rw [map_add, hpx, hpy]⟩)
        (fun c x _ ⟨px, hpx⟩ => ⟨c • px, by rw [map_smul, hpx]⟩) hu
      rintro _ rfl
      refine ⟨MvPolynomial.monomial 0 1, ?_⟩
      have h0 : mdeg (0 : Fin d →₀ ℕ) = 0 := rfl
      rw [symLift_monomial, if_pos h0, one_smul, ordMon_zero]
  | succ m ih =>
      intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      suffices h2 : ∃ (p : MvPolynomial (Fin d) ℂ) (r : A),
          r ∈ algFilt e m ∧ u₂ = symLift e (m + 1) p + r by
        obtain ⟨p, r, hr, rfl⟩ := h2
        exact ⟨p, u₁ + r, add_mem hu₁ hr, by abel⟩
      refine Submodule.span_induction ?_ ⟨0, 0, zero_mem _, by simp⟩
        (fun x y _ _ ⟨px, rx, hrx, hx⟩ ⟨py, ry, hry, hy⟩ =>
          ⟨px + py, rx + ry, add_mem hrx hry, by rw [map_add, hx, hy]; abel⟩)
        (fun c x _ ⟨px, rx, hrx, hx⟩ =>
          ⟨c • px, c • rx, Submodule.smul_mem _ c hrx, by rw [map_smul, hx, smul_add]⟩) hu₂
      rintro _ ⟨i, v, hv, rfl⟩
      have hmul_sym : ∀ p : MvPolynomial (Fin d) ℂ,
          e i * symLift e m p - symLift e (m + 1) (MvPolynomial.X i * p) ∈ algFilt e m := by
        intro p
        refine MvPolynomial.induction_on' p (fun α c => ?_) (fun q₁ q₂ h₁ h₂ => ?_)
        · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
            symLift_monomial, symLift_monomial]
          have hiff : mdeg (Finsupp.single i 1 + α) = m + 1 ↔ mdeg α = m := by
            rw [mdeg_add, mdeg_single]; omega
          by_cases hm : mdeg α = m
          · rw [if_pos hm, if_pos (hiff.mpr hm), mul_smul_comm, ← smul_sub, add_comm]
            exact Submodule.smul_mem _ c (hm ▸ gen_mul_ordMon_sub e hcomm i α)
          · rw [if_neg hm, if_neg (mt hiff.mp hm), mul_zero, sub_zero]; exact zero_mem _
        · rw [map_add, mul_add, mul_add, map_add]
          have hsplit : e i * symLift e m q₁ + e i * symLift e m q₂ -
              (symLift e (m + 1) (MvPolynomial.X i * q₁) +
                symLift e (m + 1) (MvPolynomial.X i * q₂)) =
              (e i * symLift e m q₁ - symLift e (m + 1) (MvPolynomial.X i * q₁)) +
              (e i * symLift e m q₂ - symLift e (m + 1) (MvPolynomial.X i * q₂)) := by abel
          rw [hsplit]; exact add_mem h₁ h₂
      rcases m with _ | m'
      · obtain ⟨pv, rfl⟩ := ih hv
        exact ⟨MvPolynomial.X i * pv,
          e i * symLift e 0 pv - symLift e 1 (MvPolynomial.X i * pv),
          hmul_sym pv, by abel⟩
      · obtain ⟨pv, rv, hrv, rfl⟩ := ih hv
        refine ⟨MvPolynomial.X i * pv,
          (e i * symLift e (m' + 1) pv - symLift e (m' + 2) (MvPolynomial.X i * pv)) + e i * rv,
          add_mem (hmul_sym pv) (gen_mul_mem_algFilt e i hrv), ?_⟩
        rw [mul_add]; abel

private lemma symLift_zero_mul {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1)
    (p q : MvPolynomial (Fin d) ℂ) :
    symLift e 0 p * symLift e 0 q = symLift e 0 (p * q) := by
  refine MvPolynomial.induction_on' p (fun α c => ?_)
    (fun p₁ p₂ h₁ h₂ => by rw [map_add, add_mul, add_mul, map_add, h₁, h₂])
  refine MvPolynomial.induction_on' q (fun β c' => ?_)
    (fun q₁ q₂ k₁ k₂ => by rw [map_add, mul_add, mul_add, map_add, k₁, k₂])
  rw [MvPolynomial.monomial_mul, symLift_monomial, symLift_monomial, symLift_monomial]
  by_cases hα : mdeg α = 0
  · by_cases hβ : mdeg β = 0
    · have hαβ : mdeg (α + β) = 0 := by rw [mdeg_add, hα, hβ]
      rw [if_pos hα, if_pos hβ, if_pos hαβ, smul_mul_smul_comm,
        (ordMon_mul_sub e hcomm 0 α β hα).1 rfl]
    · have hαβ : mdeg (α + β) ≠ 0 := by rw [mdeg_add, hα, zero_add]; exact hβ
      rw [if_neg hβ, if_neg hαβ, mul_zero]
  · have hαβ : mdeg (α + β) ≠ 0 := by rw [mdeg_add]; omega
    rw [if_neg hα, if_neg hαβ, zero_mul]

private lemma symLift_hom_mul_sub {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1)
    {p q : MvPolynomial (Fin d) ℂ} {a b : ℕ}
    (hp : MvPolynomial.IsHomogeneous p a) (hq : MvPolynomial.IsHomogeneous q b) :
    (a + b = 0 → symLift e a p * symLift e b q = symLift e 0 (p * q)) ∧
    (∀ m, a + b = m + 1 →
      symLift e a p * symLift e b q - symLift e (m + 1) (p * q) ∈ algFilt e m) := by
  have hps : ∀ α ∈ p.support, mdeg α = a := fun α hα => by
    simpa [mdeg, Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hα)
  have hqs : ∀ β ∈ q.support, mdeg β = b := fun β hβ => by
    simpa [mdeg, Finsupp.weight_apply, Finsupp.sum] using hq (MvPolynomial.mem_support_iff.mp hβ)
  have hp_eq : p = ∑ α ∈ p.support, MvPolynomial.monomial α (MvPolynomial.coeff α p) :=
    p.as_sum
  have hq_eq : q = ∑ β ∈ q.support, MvPolynomial.monomial β (MvPolynomial.coeff β q) :=
    q.as_sum
  constructor
  · intro h0
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact symLift_zero_mul e hcomm p q
  · intro m hm
    have hlhs : symLift e a p * symLift e b q =
        ∑ α ∈ p.support, ∑ β ∈ q.support,
          symLift e a (MvPolynomial.monomial α (MvPolynomial.coeff α p)) *
            symLift e b (MvPolynomial.monomial β (MvPolynomial.coeff β q)) := by
      conv_lhs => rw [hp_eq, hq_eq]
      rw [map_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hmul : symLift e (m + 1) (p * q) =
        ∑ α ∈ p.support, ∑ β ∈ q.support,
          symLift e (m + 1) (MvPolynomial.monomial α (MvPolynomial.coeff α p) *
            MvPolynomial.monomial β (MvPolynomial.coeff β q)) := by
      conv_lhs => rw [hp_eq]
      conv_lhs => arg 2; arg 2; rw [hq_eq]
      rw [Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
    rw [hlhs, hmul, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun β hβ => ?_
    have hαa := hps α hα
    have hβb := hqs β hβ
    have hαβ : mdeg (α + β) = m + 1 := by rw [mdeg_add, hαa, hβb, hm]
    rw [MvPolynomial.monomial_mul, symLift_monomial, symLift_monomial, symLift_monomial,
      if_pos hαa, if_pos hβb, if_pos hαβ, smul_mul_smul_comm, ← smul_sub]
    rcases a with _ | a'
    · rw [(ordMon_mul_sub e hcomm 0 α β hαa).1 rfl, sub_self, smul_zero]; exact zero_mem _
    · have hsub := (ordMon_mul_sub e hcomm (a' + 1) α β hαa).2 a' rfl
      have heq : a' + mdeg β = m := by omega
      exact Submodule.smul_mem _ _ (heq ▸ hsub)

private lemma symLift_eq_homComp {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ} (e : Fin d → A)
    (n : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    symLift e n (MvPolynomial.homogeneousComponent n p) = symLift e n p := by
  refine MvPolynomial.induction_on' p (fun α c => ?_)
    (fun q₁ q₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
  have hhom : MvPolynomial.IsHomogeneous (MvPolynomial.monomial α c) (mdeg α) :=
    MvPolynomial.isHomogeneous_monomial c rfl
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  by_cases h : mdeg α = n
  · rw [if_pos h.symm]
  · rw [if_neg (Ne.symm h), map_zero, symLift_monomial, if_neg h]

private lemma homComp_mul {d : ℕ} (n : ℕ) (f p : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.homogeneousComponent n (f * p) =
      ∑ a ∈ Finset.range (n + 1),
        MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent (n - a) p := by
  ext α
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_mul]
  by_cases hα : α.degree = n
  · rw [if_pos hα, Finset.sum_comm]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hdeg : uv.1.degree + uv.2.degree = n := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp huv, hα]
    rw [Finset.sum_eq_single uv.1.degree]
    · have h2 : uv.2.degree = n - uv.1.degree := by omega
      simp only [if_true, h2]
    · intro a _ hne
      simp only [if_neg hne.symm, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hα]
    refine (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun uv huv => ?_).symm
    have hlt : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : uv.1.degree = a
    · have h2 : uv.2.degree ≠ n - a := fun h2 => hα (by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp huv, map_add, h1, h2]; omega)
      simp only [if_neg h2, mul_zero]
    · simp only [if_neg h1, zero_mul]

private lemma isNoetherianRing_of_lie_gens {A : Type} [Ring A] [Algebra ℂ A] {d : ℕ}
    (e : Fin d → A)
    (hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1)
    (hexh : ∀ u : A, ∃ n : ℕ, u ∈ algFilt e n) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let S := MvPolynomial (Fin d) ℂ
  let inLead (n : ℕ) (p : S) : Prop :=
    match n with
    | 0 => symLift e 0 p ∈ J
    | m + 1 => ∃ r ∈ algFilt e m, symLift e (m + 1) p + r ∈ J
  have hin_zero : ∀ n, inLead n 0 := fun n => by
    cases n with
    | zero => simp [inLead]
    | succ m => exact ⟨0, zero_mem _, by simp⟩
  have hin_add : ∀ n p q, inLead n p → inLead n q → inLead n (p + q) := fun n p q hp hq => by
    cases n with
    | zero => change symLift e 0 (p + q) ∈ J; rw [map_add]; exact J.add_mem hp hq
    | succ m =>
        obtain ⟨rp, hrp, hjp⟩ := hp
        obtain ⟨rq, hrq, hjq⟩ := hq
        refine ⟨rp + rq, add_mem hrp hrq, ?_⟩
        have : symLift e (m + 1) (p + q) + (rp + rq) =
            (symLift e (m + 1) p + rp) + (symLift e (m + 1) q + rq) := by rw [map_add]; abel
        rw [this]; exact J.add_mem hjp hjq
  have hin_mul : ∀ {a b : ℕ} {f p : S},
      MvPolynomial.IsHomogeneous f a → MvPolynomial.IsHomogeneous p b →
      inLead b p → inLead (a + b) (f * p) := by
    intro a b f p hf hp hpb
    have hms := symLift_hom_mul_sub e hcomm hf hp
    cases b with
    | zero =>
        cases a with
        | zero =>
            change symLift e 0 (f * p) ∈ J
            rw [← hms.1 rfl]; exact J.mul_mem_left _ hpb
        | succ a' =>
            refine ⟨symLift e (a' + 1) f * symLift e 0 p - symLift e (a' + 1) (f * p),
              hms.2 a' (by omega), ?_⟩
            have : symLift e (a' + 1) (f * p) +
                (symLift e (a' + 1) f * symLift e 0 p - symLift e (a' + 1) (f * p)) =
                symLift e (a' + 1) f * symLift e 0 p := by abel
            rw [this]; exact J.mul_mem_left _ hpb
    | succ b' =>
        obtain ⟨r, hr, hj⟩ := hpb
        change ∃ r' ∈ algFilt e (a + b'), symLift e (a + b' + 1) (f * p) + r' ∈ J
        refine ⟨(symLift e a f * symLift e (b' + 1) p - symLift e (a + b' + 1) (f * p)) +
          symLift e a f * r,
          add_mem (hms.2 (a + b') (by omega))
            (algFilt_mul e (symLift_mem_algFilt e a f) hr), ?_⟩
        have : symLift e (a + b' + 1) (f * p) +
            ((symLift e a f * symLift e (b' + 1) p - symLift e (a + b' + 1) (f * p)) +
              symLift e a f * r) =
            symLift e a f * (symLift e (b' + 1) p + r) := by rw [mul_add]; abel
        rw [this]; exact J.mul_mem_left _ hj
  let IJ : Ideal S :=
    { carrier := {p : S | ∀ n : ℕ, inLead n (MvPolynomial.homogeneousComponent n p)}
      zero_mem' := fun n => by rw [map_zero]; exact hin_zero n
      add_mem' := fun {p q} hp hq n => by rw [map_add]; exact hin_add n _ _ (hp n) (hq n)
      smul_mem' := fun f {p} hp n => by
        change inLead n (MvPolynomial.homogeneousComponent n (f * p))
        rw [homComp_mul]
        have hrec : ∀ T : Finset ℕ, (∀ a ∈ T, a ≤ n) →
            inLead n (∑ a ∈ T, MvPolynomial.homogeneousComponent a f *
              MvPolynomial.homogeneousComponent (n - a) p) := by
          intro T
          refine Finset.induction_on T (fun _ => hin_zero n) fun a R ha ih hR => ?_
          rw [Finset.sum_insert ha]
          refine hin_add n _ _ ?_ (ih fun x hx => hR x (Finset.mem_insert_of_mem hx))
          have hle : a ≤ n := hR a (Finset.mem_insert_self a R)
          have hstep : inLead (a + (n - a))
              (MvPolynomial.homogeneousComponent a f *
                MvPolynomial.homogeneousComponent (n - a) p) :=
            hin_mul (MvPolynomial.homogeneousComponent_isHomogeneous a f)
              (MvPolynomial.homogeneousComponent_isHomogeneous (n - a) p) (hp (n - a))
          have heq : a + (n - a) = n := by omega
          rwa [heq] at hstep
        exact hrec (Finset.range (n + 1)) fun a ha =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp ha) }
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian IJ
  let pairs : Finset (ℕ × S) :=
    F.biUnion fun g => (Finset.range (g.totalDegree + 1)).image
      fun m => (m, MvPolynomial.homogeneousComponent m g)
  have hpairs_lead : ∀ x ∈ pairs,
      MvPolynomial.IsHomogeneous x.2 x.1 ∧ inLead x.1 x.2 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨g, hgF, hxm⟩
    rcases Finset.mem_image.mp hxm with ⟨m, _, rfl⟩
    have hgI : g ∈ IJ := hF ▸ Ideal.subset_span hgF
    exact ⟨MvPolynomial.homogeneousComponent_isHomogeneous m g, hgI m⟩
  have hlift : ∀ x : pairs, ∃ u : A, u ∈ J ∧
      (x.1.1 = 0 → u = symLift e 0 x.1.2) ∧
      (∀ m, x.1.1 = m + 1 → ∃ r ∈ algFilt e m, u = symLift e (m + 1) x.1.2 + r) := by
    intro ⟨x, hx⟩
    have hl := (hpairs_lead x hx).2
    cases h1 : x.1 with
    | zero =>
        rw [h1] at hl
        exact ⟨symLift e 0 x.2, hl, fun _ => rfl, fun m hm => by omega⟩
    | succ m =>
        rw [h1] at hl
        obtain ⟨r, hr, hj⟩ := hl
        exact ⟨symLift e (m + 1) x.2 + r, hj, fun h => by omega,
          fun m' hm' => by obtain rfl : m' = m := Nat.succ.inj hm'.symm; exact ⟨r, hr, rfl⟩⟩
  choose uGen huGen_mem huGen_zero huGen_succ using hlift
  let gens : Finset A := Finset.univ.image uGen
  let J0 : Ideal A := Ideal.span (gens : Set A)
  have hJ0_le : J0 ≤ J := Ideal.span_le.mpr (by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, _, rfl⟩
    exact huGen_mem x)
  have huGen_J0 : ∀ x : pairs, uGen x ∈ J0 := fun x =>
    Ideal.subset_span (Finset.mem_image_of_mem uGen (Finset.mem_univ x))
  have hspan_hom : ∀ (n : ℕ) (p : S),
      MvPolynomial.IsHomogeneous p n → inLead n p →
      ∃ c : pairs → S,
        (∀ x : pairs, x.1.1 ≤ n → MvPolynomial.IsHomogeneous (c x) (n - x.1.1)) ∧
        p = ∑ x : pairs, if x.1.1 ≤ n then c x * x.1.2 else 0 := by
    intro n p hp hpl
    have hpI : p ∈ IJ := fun k => by
      by_cases hk : k = n
      · subst hk; rwa [MvPolynomial.homogeneousComponent_eq_self hp]
      · rw [MvPolynomial.homogeneousComponent_of_mem hp, if_neg hk]
        exact hin_zero k
    rw [← hF, Submodule.mem_span_finset] at hpI
    obtain ⟨cf, _, hcf⟩ := hpI
    replace hcf : ∑ g ∈ F, cf g * g = p := hcf
    have hg_sum : ∀ g ∈ F, g = ∑ m ∈ Finset.range (g.totalDegree + 1),
        MvPolynomial.homogeneousComponent m g := fun g _ =>
      (MvPolynomial.sum_homogeneousComponent (φ := g)).symm
    refine ⟨fun x =>
      if x.1.1 ≤ n then
        MvPolynomial.homogeneousComponent (n - x.1.1)
          (∑ g ∈ F, if x.1.1 < g.totalDegree + 1 ∧
              x.1.2 = MvPolynomial.homogeneousComponent x.1.1 g then cf g else 0)
      else 0,
      fun x hx => by
        dsimp only
        rw [if_pos hx]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _,
      ?_⟩
    have hpn : p = MvPolynomial.homogeneousComponent n p :=
      (MvPolynomial.homogeneousComponent_eq_self hp).symm
    conv_lhs => rw [hpn, ← hcf, map_sum]
    have hterm : ∀ g ∈ F,
        MvPolynomial.homogeneousComponent n (cf g * g) =
        ∑ m ∈ Finset.range (g.totalDegree + 1),
          if m ≤ n then
            MvPolynomial.homogeneousComponent (n - m) (cf g) *
            MvPolynomial.homogeneousComponent m g
          else 0 := by
      intro g hg
      have hlhs : MvPolynomial.homogeneousComponent n (cf g * g) =
          ∑ m ∈ Finset.range (g.totalDegree + 1),
            MvPolynomial.homogeneousComponent n
              (cf g * MvPolynomial.homogeneousComponent m g) := by
        rw [show cf g * g = cf g * ∑ m ∈ Finset.range (g.totalDegree + 1),
          MvPolynomial.homogeneousComponent m g from congr_arg (cf g * ·) (hg_sum g hg),
          Finset.mul_sum, map_sum]
      rw [hlhs]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [homComp_mul]
      have hhm : MvPolynomial.IsHomogeneous (MvPolynomial.homogeneousComponent m g) m :=
        MvPolynomial.homogeneousComponent_isHomogeneous m g
      by_cases hmn : m ≤ n
      · rw [if_pos hmn]
        rw [Finset.sum_eq_single (n - m)]
        · have heq : n - (n - m) = m := by omega
          simp only [heq, MvPolynomial.homogeneousComponent_eq_self hhm]
        · intro a ha hne
          have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have h2ne : n - a ≠ m := by omega
          rw [MvPolynomial.homogeneousComponent_of_mem hhm, if_neg h2ne, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hmn]
        refine Finset.sum_eq_zero fun a _ => ?_
        have h2ne : n - a ≠ m := by omega
        rw [MvPolynomial.homogeneousComponent_of_mem hhm, if_neg h2ne, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    trans ∑ x ∈ pairs, if x.1 ≤ n then
        (∑ g ∈ F, if x.1 < g.totalDegree + 1 ∧
            x.2 = MvPolynomial.homogeneousComponent x.1 g then
            MvPolynomial.homogeneousComponent (n - x.1) (cf g) else 0) * x.2
      else 0
    · trans ∑ g ∈ F, ∑ x ∈ pairs,
          if x.1 ≤ n ∧ x.1 < g.totalDegree + 1 ∧
            x.2 = MvPolynomial.homogeneousComponent x.1 g then
            MvPolynomial.homogeneousComponent (n - x.1) (cf g) * x.2
          else 0
      · refine Finset.sum_congr rfl fun g hg => ?_
        let mkPair (m : ℕ) : ℕ × S := (m, MvPolynomial.homogeneousComponent m g)
        have hsub : (Finset.range (g.totalDegree + 1)).image mkPair ⊆ pairs := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hm⟩
        symm
        rw [← Finset.sum_subset hsub (fun x _ hx => by
          rw [if_neg]; rintro ⟨_, hlt, heq⟩
          exact hx (Finset.mem_image.mpr ⟨x.1, Finset.mem_range.mpr hlt, Prod.ext rfl heq.symm⟩)),
          Finset.sum_image (fun m₁ _ m₂ _ h => congr_arg Prod.fst h)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlt : m < g.totalDegree + 1 := Finset.mem_range.mp hm
        by_cases hmn : m ≤ n <;> simp [mkPair, hmn, hlt]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxn : x.1 ≤ n
        · simp only [hxn, true_and, if_true, Finset.sum_mul, ite_mul, zero_mul]
        · simp only [hxn, false_and, if_false, Finset.sum_const_zero]
    · rw [← Finset.sum_attach pairs]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxn : x.1.1 ≤ n
      · simp only [hxn, if_true, map_sum]
        congr 1; refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hc : x.1.1 < g.totalDegree + 1 ∧
            x.1.2 = MvPolynomial.homogeneousComponent x.1.1 g
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc, map_zero]
      · simp only [hxn, if_false]
  have hfilt_le : ∀ n : ℕ, ∀ u ∈ algFilt e n, u ∈ J → u ∈ J0 := by
    intro n
    induction n with
    | zero =>
        intro u hu huJ
        obtain ⟨p, rfl⟩ := algFilt_decomp e hcomm 0 hu
        rw [← symLift_eq_homComp] at huJ ⊢
        set p0 := MvPolynomial.homogeneousComponent 0 p
        obtain ⟨c, hc_hom, hp0⟩ :=
          hspan_hom 0 p0 (MvPolynomial.homogeneousComponent_isHomogeneous 0 p) huJ
        rw [hp0, map_sum]
        refine Submodule.sum_mem J0 fun x _ => ?_
        by_cases hx : x.1.1 ≤ 0
        · have hx0 : x.1.1 = 0 := Nat.eq_zero_of_le_zero hx
          rw [if_pos hx]
          have hxh := (hpairs_lead x.1 x.2).1
          rw [hx0] at hxh
          have hch := hc_hom x hx
          simp only [hx0, Nat.sub_zero] at hch
          rw [← (symLift_hom_mul_sub e hcomm hch hxh).1 rfl, ← huGen_zero x hx0]
          exact J0.mul_mem_left _ (huGen_J0 x)
        · rw [if_neg hx, map_zero]; exact zero_mem _
    | succ m ih =>
        intro u hu huJ
        obtain ⟨p, r, hr, rfl⟩ := algFilt_decomp e hcomm (m + 1) hu
        rw [← symLift_eq_homComp] at huJ ⊢
        set pm := MvPolynomial.homogeneousComponent (m + 1) p
        have hpl : inLead (m + 1) pm := ⟨r, hr, huJ⟩
        obtain ⟨c, hc_hom, hpm⟩ :=
          hspan_hom (m + 1) pm (MvPolynomial.homogeneousComponent_isHomogeneous (m + 1) p) hpl
        let approx : A :=
          ∑ x : pairs, if x.1.1 ≤ m + 1 then symLift e (m + 1 - x.1.1) (c x) * uGen x else 0
        have happrox_J0 : approx ∈ J0 := Submodule.sum_mem J0 fun x _ => by
          by_cases hx : x.1.1 ≤ m + 1
          · rw [if_pos hx]; exact J0.mul_mem_left _ (huGen_J0 x)
          · rw [if_neg hx]; exact zero_mem _
        have hdiff_filt : (symLift e (m + 1) pm + r) - approx ∈ algFilt e m := by
          have h1 : symLift e (m + 1) pm - approx ∈ algFilt e m := by
            have hlhs : symLift e (m + 1) pm = ∑ x : pairs, symLift e (m + 1)
                (if x.1.1 ≤ m + 1 then c x * x.1.2 else 0) := by
              rw [hpm, map_sum]
            rw [hlhs]
            dsimp only [approx]
            rw [← Finset.sum_sub_distrib]
            refine Submodule.sum_mem _ fun x _ => ?_
            by_cases hx : x.1.1 ≤ m + 1
            · simp only [if_pos hx]
              have hxh := (hpairs_lead x.1 x.2).1
              have hch := hc_hom x hx
              have hms := (symLift_hom_mul_sub e hcomm hch hxh).2 m (by omega)
              cases hxk : x.1.1 with
              | zero =>
                  rw [huGen_zero x hxk]
                  have hsub := Submodule.neg_mem _ hms
                  rw [neg_sub] at hsub
                  simpa only [hxk] using hsub
              | succ k =>
                  obtain ⟨rx, hrx, hux⟩ := huGen_succ x k hxk
                  rw [hux, mul_add]
                  have hsub := Submodule.neg_mem _ hms
                  rw [neg_sub] at hsub
                  simp only [hxk] at hsub ⊢
                  have hmul_r : symLift e (m + 1 - (k + 1)) (c x) * rx ∈ algFilt e m :=
                    algFilt_mono e (by omega)
                      (algFilt_mul e (symLift_mem_algFilt e _ (c x)) hrx)
                  have : symLift e (m + 1) (c x * x.1.2) -
                      (symLift e (m + 1 - (k + 1)) (c x) * symLift e (k + 1) x.1.2 +
                       symLift e (m + 1 - (k + 1)) (c x) * rx) =
                      (symLift e (m + 1) (c x * x.1.2) -
                       symLift e (m + 1 - (k + 1)) (c x) * symLift e (k + 1) x.1.2) -
                      symLift e (m + 1 - (k + 1)) (c x) * rx := by abel
                  rw [this]
                  exact sub_mem hsub hmul_r
            · simp [hx]
          have : symLift e (m + 1) pm + r - approx = (symLift e (m + 1) pm - approx) + r := by
            abel
          rw [this]; exact add_mem h1 hr
        have hdiff_J0 : (symLift e (m + 1) pm + r) - approx ∈ J0 :=
          ih _ hdiff_filt (J.sub_mem huJ (hJ0_le happrox_J0))
        have : symLift e (m + 1) pm + r = ((symLift e (m + 1) pm + r) - approx) + approx := by
          abel
        rw [this]; exact J0.add_mem hdiff_J0 happrox_J0
  refine ⟨gens, le_antisymm hJ0_le fun u huJ => ?_⟩
  obtain ⟨n, hn⟩ := hexh u
  exact hfilt_le n u hn huJ

private lemma uea_ι_lie {L : Type} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
        UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x := by
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ L)
  simpa only [LieRing.of_associative_ring_bracket] using
    (UniversalEnvelopingAlgebra.ι ℂ (L := L)).map_lie x y

private lemma uea_subalg_eq_top {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ L))
    (hι : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x ∈ S) : S = ⊤ := by
  let _ := LieRing.ofAssociativeRing (A := S)
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ L)
  let toS : L →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hι x⟩
      map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι ℂ) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι ℂ) c x)
      map_lie' := fun {x y} => Subtype.ext (uea_ι_lie x y) }
  let liftS : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] S := UniversalEnvelopingAlgebra.lift ℂ toS
  have hid : S.val.comp liftS = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x => ?_
    change (liftS (UniversalEnvelopingAlgebra.ι ℂ x) : UniversalEnvelopingAlgebra ℂ L) =
      UniversalEnvelopingAlgebra.ι ℂ x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  rw [eq_top_iff]
  intro u _
  have hu : (liftS u : UniversalEnvelopingAlgebra ℂ L) = u := AlgHom.congr_fun hid u
  exact hu ▸ (liftS u).2

private lemma isNoetherianRing_uea (g : Type)
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] :
    IsNoetherianRing (UniversalEnvelopingAlgebra ℂ g) := by
  let b := Module.finBasis ℂ g
  let d := Module.finrank ℂ g
  let e : Fin d → UniversalEnvelopingAlgebra ℂ g :=
    fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)
  have hlin_mem : ∀ x : g, UniversalEnvelopingAlgebra.ι ℂ x ∈ algFilt e 1 := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (gen_mem_algFilt e i)
  have hcomm : ∀ i j : Fin d, e i * e j - e j * e i ∈ algFilt e 1 := fun i j => by
    rw [← uea_ι_lie (b i) (b j)]; exact hlin_mem ⁅b i, b j⁆
  have hexh : ∀ u : UniversalEnvelopingAlgebra ℂ g, ∃ n : ℕ, u ∈ algFilt e n := by
    let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ g) :=
      { carrier := {u | ∃ n : ℕ, u ∈ algFilt e n}
        mul_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, algFilt_mul e hp hq⟩
        one_mem' := ⟨0, one_mem_algFilt e 0⟩
        add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ =>
          ⟨max p q, add_mem (algFilt_mono e (le_max_left p q) hp)
            (algFilt_mono e (le_max_right p q) hq)⟩
        zero_mem' := ⟨0, zero_mem _⟩
        algebraMap_mem' := fun c =>
          ⟨0, by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (one_mem_algFilt e 0)⟩ }
    have htop : S = ⊤ := uea_subalg_eq_top S fun x => ⟨1, hlin_mem x⟩
    intro u; exact (Subalgebra.ext_iff.mp htop u).mpr Algebra.mem_top
  exact isNoetherianRing_of_lie_gens e hcomm hexh

end FilteredNoetherian

section ParabolicCatOAbelian

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
  (Δ : (LieAlgebra.IsKilling.rootSystem h).Base) (I : Set h.root)

omit [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g] [h.IsCartanSubalgebra] in
private lemma weight_components_mem_card {M : Type} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra ℂ g) M]
    (K : Submodule (UniversalEnvelopingAlgebra ℂ g) M) :
    ∀ (n : ℕ) (s : Finset (Module.Dual ℂ h)) (f : Module.Dual ℂ h → M),
      s.card = n →
      (∀ lam ∈ s, ∀ x : h,
        (UniversalEnvelopingAlgebra.ι ℂ x.1) • f lam =
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (lam x) • f lam) →
      (∑ lam ∈ s, f lam) ∈ K →
      ∀ lam ∈ s, f lam ∈ K
  | 0, s, _, hs, _, _, _, hlam => by rw [Finset.card_eq_zero.mp hs] at hlam; cases hlam
  | 1, s, f, hs, _, hsum, lam, hlam => by
      obtain ⟨μ, rfl⟩ := Finset.card_eq_one.mp hs
      rcases Finset.mem_singleton.mp hlam with rfl
      simpa only [Finset.sum_singleton] using hsum
  | n + 2, s, f, hs, hwt, hsum, lam, hlam => by
      have hex_ne : ∃ ν ∈ s, ν ≠ lam := by
        by_contra hall; push Not at hall
        have hsub : s ⊆ {lam} := fun ν hν => Finset.mem_singleton.mpr (hall ν hν)
        have := Finset.card_le_card hsub; rw [hs, Finset.card_singleton] at this; omega
      obtain ⟨ν, hνs, hνne⟩ := hex_ne
      have hex_x : ∃ x : h, lam x ≠ ν x := by
        by_contra hall; push Not at hall; exact hνne (LinearMap.ext hall).symm
      obtain ⟨x, hx⟩ := hex_x
      let op : UniversalEnvelopingAlgebra ℂ g :=
        UniversalEnvelopingAlgebra.ι ℂ x.1 -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (ν x)
      have hop : op • (∑ μ ∈ s, f μ) ∈ K := K.smul_mem op hsum
      have happ : ∀ μ ∈ s, op • f μ =
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (μ x - ν x) • f μ := fun μ hμ => by
        dsimp only [op]; rw [sub_smul, hwt μ hμ x, map_sub, sub_smul]
      rw [Finset.smul_sum, Finset.sum_congr rfl happ, ← Finset.add_sum_erase s _ hνs,
        sub_self, map_zero, zero_smul, zero_add] at hop
      have hcard' : (s.erase ν).card = n + 1 := by
        rw [Finset.card_erase_of_mem hνs, hs]; rfl
      have hwt' : ∀ μ ∈ s.erase ν, ∀ y : h,
          (UniversalEnvelopingAlgebra.ι ℂ y.1) •
            (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (μ x - ν x) • f μ) =
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (μ y) •
            (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (μ x - ν x) • f μ) := by
        intro μ hμ y
        rw [smul_smul, ← Algebra.commutes, ← smul_smul,
          hwt μ (Finset.mem_of_mem_erase hμ) y, smul_smul, Algebra.commutes, ← smul_smul]
      have hscaled := weight_components_mem_card K (n + 1) (s.erase ν) _ hcard' hwt' hop lam
        (Finset.mem_erase.mpr ⟨hνne.symm, hlam⟩)
      have h := K.smul_mem (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (lam x - ν x)⁻¹) hscaled
      rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hx), map_one, one_smul] at h

omit [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g] [h.IsCartanSubalgebra] in
private lemma weight_span_of_injective {X Y : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ g)}
    (i : X ⟶ Y) (hi : Function.Injective i.hom)
    (hY : Submodule.span ℂ {n : Y | ∃ lam : Module.Dual ℂ h,
        ∀ x : h, (UniversalEnvelopingAlgebra.ι ℂ x.1) • n = lam x • n} = ⊤) :
    Submodule.span ℂ {m : X | ∃ lam : Module.Dual ℂ h,
      ∀ x : h, (UniversalEnvelopingAlgebra.ι ℂ x.1) • m = lam x • m} = ⊤ := by
  have hdecomp : ∀ n : Y, ∃ (s : Finset (Module.Dual ℂ h)) (f : Module.Dual ℂ h → Y),
      (∀ lam ∈ s, ∀ x : h, (UniversalEnvelopingAlgebra.ι ℂ x.1) • f lam =
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (lam x) • f lam) ∧
      n = ∑ lam ∈ s, f lam := by
    intro n
    have hn : n ∈ Submodule.span ℂ {n : Y | ∃ lam : Module.Dual ℂ h,
        ∀ x : h, (UniversalEnvelopingAlgebra.ι ℂ x.1) • n = lam x • n} := hY ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ⟨∅, 0, by simp, by simp⟩ ?_ ?_ hn
    · rintro v ⟨lam, hlam⟩
      exact ⟨{lam}, fun _ => v, fun μ hμ x => by
        rcases Finset.mem_singleton.mp hμ with rfl
        rw [hlam x, algebraMap_smul], by simp⟩
    · rintro _ _ _ _ ⟨s₁, f₁, hw₁, rfl⟩ ⟨s₂, f₂, hw₂, rfl⟩
      refine ⟨s₁ ∪ s₂, fun lam => (if lam ∈ s₁ then f₁ lam else 0) +
        (if lam ∈ s₂ then f₂ lam else 0), fun lam _ x => ?_, ?_⟩
      · rw [smul_add, smul_add]
        congr 1
        · by_cases h1 : lam ∈ s₁
          · simp only [if_pos h1]; exact hw₁ lam h1 x
          · simp only [if_neg h1, smul_zero]
        · by_cases h2 : lam ∈ s₂
          · simp only [if_pos h2]; exact hw₂ lam h2 x
          · simp only [if_neg h2, smul_zero]
      · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    · rintro c _ _ ⟨s, f, hw, rfl⟩
      refine ⟨s, fun lam => algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) c • f lam,
        fun lam hl x => ?_, ?_⟩
      · rw [smul_smul, ← Algebra.commutes, ← smul_smul, hw lam hl x,
          smul_smul, Algebra.commutes, ← smul_smul]
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ =>
          (algebraMap_smul (UniversalEnvelopingAlgebra ℂ g) c _).symm
  rw [eq_top_iff]
  intro m _
  obtain ⟨s, f, hwf, him⟩ := hdecomp (i.hom m)
  have hmem : ∀ lam ∈ s, f lam ∈ LinearMap.range i.hom :=
    weight_components_mem_card h (LinearMap.range i.hom) s.card s f rfl hwf
      (him ▸ LinearMap.mem_range_self i.hom m)
  choose gFn hgFn using fun lam : s => hmem lam.1 lam.2
  have hm_eq : m = ∑ lam : s, gFn lam := hi (by
    rw [map_sum, him, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun lam _ => (hgFn lam).symm)
  rw [hm_eq]
  refine Submodule.sum_mem _ fun lam _ => Submodule.subset_span ⟨lam.1, fun x => hi ?_⟩
  rw [← algebraMap_smul (UniversalEnvelopingAlgebra ℂ g) (lam.1 x) (gFn lam),
    i.hom.map_smul, i.hom.map_smul, hgFn lam, hwf lam.1 lam.2 x]

private lemma parabolicCatO_closed_iso :
    (isInParabolicCatO h Δ I).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    let eqv : X ≃ₗ[UniversalEnvelopingAlgebra ℂ g] Y := e.toLinearEquiv
    let eqvC : X ≃ₗ[ℂ] Y :=
      { eqv.toAddEquiv with
        map_smul' := fun c x => eqv.map_smul (algebraMap ℂ _ c) x }
    rcases hX with ⟨hfg, hwt, hloc⟩
    have : Module.Finite (UniversalEnvelopingAlgebra ℂ g) X := hfg
    refine ⟨Module.Finite.equiv eqv, ?_, ?_⟩
    · rw [eq_top_iff]
      intro y _
      have hx : eqvC.symm y ∈ Submodule.span ℂ {m : X | ∃ lam : Module.Dual ℂ h,
          ∀ z : h, (UniversalEnvelopingAlgebra.ι ℂ z.1) • m = lam z • m} :=
        hwt ▸ Submodule.mem_top
      rw [show y = eqvC (eqvC.symm y) from (eqvC.apply_symm_apply y).symm]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
      rintro m ⟨lam, hlam⟩
      refine Submodule.subset_span ⟨lam, fun z => ?_⟩
      have := congr_arg eqvC (hlam z)
      rw [eqvC.map_smul] at this
      exact (eqv.map_smul _ m).symm.trans this
    · intro y
      obtain ⟨V, hVfd, hmV, hVst⟩ := hloc (eqvC.symm y)
      have : FiniteDimensional ℂ V := hVfd
      refine ⟨V.map eqvC.toLinearMap, inferInstance,
        ⟨eqvC.symm y, hmV, eqvC.apply_symm_apply y⟩, ?_⟩
      rintro z hz _ ⟨v, hv, rfl⟩
      exact ⟨(UniversalEnvelopingAlgebra.ι ℂ z) • v, hVst z hz v hv, eqv.map_smul _ v⟩

private lemma parabolicCatO_containsZero :
    (isInParabolicCatO h Δ I).ContainsZero := by
  refine ⟨⟨ModuleCat.of (UniversalEnvelopingAlgebra ℂ g) PUnit,
    ModuleCat.isZero_of_subsingleton _, inferInstance, ?_, ?_⟩⟩
  · rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact zero_mem _
  · intro m; exact ⟨⊥, inferInstance, by rw [Subsingleton.elim m 0]; exact zero_mem _,
      fun _ _ _ hv => by rw [(Submodule.mem_bot ℂ).mp hv, smul_zero]; exact zero_mem _⟩

private lemma parabolicCatO_subobject {X Y : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ g)}
    (f : X ⟶ Y) (hf : Function.Injective f.hom) (hY : isInParabolicCatO h Δ I Y) :
    isInParabolicCatO h Δ I X := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ g) := isNoetherianRing_uea g
  rcases hY with ⟨hYfg, hYwt, hYloc⟩
  have : Module.Finite (UniversalEnvelopingAlgebra ℂ g) Y := hYfg
  have : IsNoetherian (UniversalEnvelopingAlgebra ℂ g) Y := inferInstance
  have hXfg : Module.Finite (UniversalEnvelopingAlgebra ℂ g) X :=
    Module.Finite.equiv (LinearEquiv.ofInjective f.hom hf).symm
  let fC : X →ₗ[ℂ] Y :=
    { f.hom.toAddMonoidHom with
      map_smul' := fun c x => f.hom.map_smul (algebraMap ℂ _ c) x }
  refine ⟨hXfg, weight_span_of_injective h f hf hYwt, fun m => ?_⟩
  obtain ⟨V, hVfd, hmV, hVst⟩ := hYloc (fC m)
  have : FiniteDimensional ℂ V := hVfd
  let W : Submodule ℂ X := V.comap fC
  have hWfd : FiniteDimensional ℂ W := by
    let emb : W →ₗ[ℂ] V :=
      { toFun := fun w => ⟨fC w.1, w.2⟩
        map_add' := fun a b => Subtype.ext (map_add fC a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul fC c a.1) }
    exact FiniteDimensional.of_injective emb fun a b hab =>
      Subtype.ext (hf (congr_arg Subtype.val hab))
  refine ⟨W, hWfd, hmV, fun z hz w hw => ?_⟩
  change f.hom ((UniversalEnvelopingAlgebra.ι ℂ z) • w) ∈ V
  rw [f.hom.map_smul]; exact hVst z hz (fC w) hw

private lemma parabolicCatO_quotient {X Y : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ g)}
    (f : X ⟶ Y) (hf : Function.Surjective f.hom) (hX : isInParabolicCatO h Δ I X) :
    isInParabolicCatO h Δ I Y := by
  rcases hX with ⟨hXfg, hXwt, hXloc⟩
  have : Module.Finite (UniversalEnvelopingAlgebra ℂ g) X := hXfg
  let fC : X →ₗ[ℂ] Y :=
    { f.hom.toAddMonoidHom with
      map_smul' := fun c x => f.hom.map_smul (algebraMap ℂ _ c) x }
  refine ⟨Module.Finite.of_surjective f.hom hf, ?_, fun y => ?_⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ Submodule.span ℂ _ := hXwt ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun c a _ ha => by change fC (c • a) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro m ⟨lam, hlam⟩
    refine Submodule.subset_span ⟨lam, fun z => ?_⟩
    rw [← f.hom.map_smul, hlam z]; exact map_smul fC (lam z) m
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨V, hVfd, hxV, hVst⟩ := hXloc x
    have : FiniteDimensional ℂ V := hVfd
    refine ⟨V.map fC, inferInstance, ⟨x, hxV, rfl⟩, ?_⟩
    rintro z hz _ ⟨v, hv, rfl⟩
    exact ⟨(UniversalEnvelopingAlgebra.ι ℂ z) • v, hVst z hz v hv, f.hom.map_smul _ v⟩

private lemma parabolicCatO_closedKernels :
    (isInParabolicCatO h Δ I).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨_, c, hc, hX, _⟩
    have hmono : Mono c.ι := Fork.IsLimit.mono hc
    exact parabolicCatO_subobject h Δ I c.ι ((ModuleCat.mono_iff_injective c.ι).mp hmono) hX

private lemma parabolicCatO_closedCokernels :
    (isInParabolicCatO h Δ I).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, c, hc, _, hY⟩
    have hepi : Epi c.π := Cofork.IsColimit.epi hc
    exact parabolicCatO_quotient h Δ I c.π ((ModuleCat.epi_iff_surjective c.π).mp hepi) hY

private lemma parabolicCatO_closedFiniteProducts :
    (isInParabolicCatO h Δ I).IsClosedUnderFiniteProducts := by
  have := parabolicCatO_closed_iso h Δ I
  refine ⟨fun J _ => ⟨?_⟩⟩
  rintro X ⟨pres⟩
  let F : J → ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ g) := fun j => pres.diag.obj ⟨j⟩
  have hF : ∀ j : J, isInParabolicCatO h Δ I (F j) := fun j => pres.prop_diag_obj ⟨j⟩
  let _ : Fintype J := Fintype.ofFinite J
  let P := ModuleCat.of (UniversalEnvelopingAlgebra ℂ g) (∀ j : J, F j)
  have hP : isInParabolicCatO h Δ I P := by
    have : ∀ j : J, Module.Finite (UniversalEnvelopingAlgebra ℂ g) (F j) := fun j => (hF j).1
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [eq_top_iff]; intro x _
      rw [(Finset.univ_sum_single x).symm]
      refine Submodule.sum_mem _ fun j _ => ?_
      let inJ : F j →ₗ[ℂ] P := LinearMap.single ℂ (fun i : J => (F i : Type)) j
      have hxj : x j ∈ Submodule.span ℂ _ := (hF j).2.1 ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by rw [Pi.single_zero]; exact zero_mem _)
        (fun a b _ _ ha hb => by rw [Pi.single_add]; exact add_mem ha hb)
        (fun c a _ ha => by
          change inJ (c • a) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c ha) hxj
      rintro m ⟨lam, hlam⟩
      refine Submodule.subset_span ⟨lam, fun z => ?_⟩
      ext k; change (UniversalEnvelopingAlgebra.ι ℂ z.1) • (Pi.single j m : ∀ i : J, F i) k =
        lam z • (Pi.single j m : ∀ i : J, F i) k
      by_cases hk : k = j
      · subst hk; simpa only [Pi.single_eq_same] using hlam z
      · simp only [Pi.single_eq_of_ne hk, smul_zero]
    · intro x
      choose V hVfd hxV hVst using fun j : J => (hF j).2.2 (x j)
      let inJ (j : J) : F j →ₗ[ℂ] P := LinearMap.single ℂ (fun i : J => (F i : Type)) j
      let W : Submodule ℂ P := ⨆ j : J, (V j).map (inJ j)
      have hWfd : FiniteDimensional ℂ W := by
        have : ∀ j : J, FiniteDimensional ℂ ↥((V j).map (inJ j)) := fun j =>
          have := hVfd j; inferInstance
        exact inferInstance
      have hxW : x ∈ W := by
        rw [(Finset.univ_sum_single x).symm]
        exact Submodule.sum_mem W fun j _ => Submodule.mem_iSup_of_mem j ⟨x j, hxV j, rfl⟩
      refine ⟨W, hWfd, hxW, fun z hz w hw => ?_⟩
      let opL : P →ₗ[ℂ] P :=
        { toFun := fun u => (UniversalEnvelopingAlgebra.ι ℂ z) • u
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun c a => by
            dsimp only [RingHom.id_apply]
            rw [← algebraMap_smul (UniversalEnvelopingAlgebra ℂ g) c a,
              ← algebraMap_smul (UniversalEnvelopingAlgebra ℂ g) c (_ • a),
              smul_smul, ← Algebra.commutes, ← smul_smul] }
      have hle : W ≤ W.comap opL := iSup_le fun j => by
        rintro _ ⟨v, hv, rfl⟩
        refine Submodule.mem_iSup_of_mem j ⟨(UniversalEnvelopingAlgebra.ι ℂ z) • v,
          hVst j z hz v hv, ?_⟩
        ext k
        change (Pi.single j ((UniversalEnvelopingAlgebra.ι ℂ z) • v) : ∀ i : J, F i) k =
          (UniversalEnvelopingAlgebra.ι ℂ z) • (Pi.single j v : ∀ i : J, F i) k
        by_cases hk : k = j
        · subst hk; simp only [Pi.single_eq_same]
        · simp only [Pi.single_eq_of_ne hk, smul_zero]
      exact hle hw
  let fan : Cone pres.diag :=
    { pt := P
      π := Discrete.natTrans fun ⟨j⟩ => ModuleCat.ofHom
        (LinearMap.proj j : (∀ i : J, F i) →ₗ[UniversalEnvelopingAlgebra ℂ g] F j) }
  have hlim : IsLimit fan :=
    { lift := fun s => ModuleCat.ofHom (LinearMap.pi fun j => (s.π.app ⟨j⟩).hom)
      fac := fun _ ⟨_⟩ => rfl
      uniq := fun _ _ hm => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j =>
        congr_fun (congr_arg DFunLike.coe (congr_arg ModuleCat.Hom.hom (hm ⟨j⟩))) x) }
  exact (isInParabolicCatO h Δ I).prop_of_iso (pres.isLimit.conePointUniqueUpToIso hlim).symm hP

end ParabolicCatOAbelian

/-! ### Section 2: `sl_3(ℂ)`, diagonal Cartan `h3`, Killing form, and `A_2` root system -/

private abbrev g3 : Type := LieAlgebra.SpecialLinear.sl (Fin 3) ℂ

private def eMat (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single i j 1

private lemma mem_sl3_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ ↔ M 0 0 + M 1 1 + M 2 2 = 0 := by
  change M.trace = 0 ↔ _
  rw [Matrix.trace_fin_three]

private def bH1 : g3 := ⟨eMat 0 0 - eMat 1 1, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bH2 : g3 := ⟨eMat 1 1 - eMat 2 2, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bE1 : g3 := ⟨eMat 0 1, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bE2 : g3 := ⟨eMat 1 2, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bE12 : g3 := ⟨eMat 0 2, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bF1 : g3 := ⟨eMat 1 0, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bF2 : g3 := ⟨eMat 2 1, (mem_sl3_iff _).mpr (by simp [eMat])⟩
private def bF12 : g3 := ⟨eMat 2 0, (mem_sl3_iff _).mpr (by simp [eMat])⟩

private lemma fin3_ne :
    (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧
    (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

private lemma sl3_decomp (X : g3) :
    X = X.1 0 0 • bH1 + (-X.1 2 2) • bH2 + X.1 0 1 • bE1 + X.1 1 2 • bE2 +
        X.1 0 2 • bE12 + X.1 1 0 • bF1 + X.1 2 1 • bF2 + X.1 2 0 • bF12 := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := (mem_sl3_iff X.1).mp X.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bH1, bH2, bE1, bE2, bE12, bF1, bF2, bF12, eMat]
  linear_combination htr

private lemma sl3_lie_val (X Y : g3) : (⁅X, Y⁆ : g3).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

private def sl3Vec : Fin 8 → g3
  | 0 => bH1 | 1 => bH2 | 2 => bE1 | 3 => bE2
  | 4 => bE12 | 5 => bF1 | 6 => bF2 | 7 => bF12

private def sl3Coord (X : g3) : Fin 8 → ℂ
  | 0 => X.1 0 0 | 1 => -X.1 2 2 | 2 => X.1 0 1 | 3 => X.1 1 2
  | 4 => X.1 0 2 | 5 => X.1 1 0 | 6 => X.1 2 1 | 7 => X.1 2 0

private def sl3Basis : Module.Basis (Fin 8) ℂ g3 :=
  Module.Basis.mk
    (v := sl3Vec)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hmat : ∀ p q : Fin 3, (∑ k : Fin 8, c k • (sl3Vec k).1) p q = 0 := fun p q => by
        have := congr_arg (fun X : g3 => X.1 p q) hc
        simpa [Finset.sum_apply] using this
      have h00 := hmat 0 0; have h22 := hmat 2 2
      have h01 := hmat 0 1; have h12 := hmat 1 2; have h02 := hmat 0 2
      have h10 := hmat 1 0; have h21 := hmat 2 1; have h20 := hmat 2 0
      simp [Fin.sum_univ_eight, sl3Vec, bH1, bH2, bE1, bE2, bE12, bF1, bF2, bF12, eMat]
        at h00 h22 h01 h12 h02 h10 h21 h20
      fin_cases i <;> assumption)
    (by
      intro X _
      rw [sl3_decomp X]
      have hmem : ∀ k : Fin 8, sl3Vec k ∈ Submodule.span ℂ (Set.range sl3Vec) := fun k =>
        Submodule.subset_span ⟨k, rfl⟩
      exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
        (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
        (Submodule.smul_mem _ _ (hmem 2))) (Submodule.smul_mem _ _ (hmem 3)))
        (Submodule.smul_mem _ _ (hmem 4))) (Submodule.smul_mem _ _ (hmem 5)))
        (Submodule.smul_mem _ _ (hmem 6))) (Submodule.smul_mem _ _ (hmem 7)))

private lemma sl3Basis_repr (X : g3) (k : Fin 8) : sl3Basis.repr X k = sl3Coord X k := by
  have heq : ∑ j : Fin 8, sl3Coord X j • sl3Basis j = X := by
    simp only [Fin.sum_univ_eight, sl3Basis, Module.Basis.coe_mk, sl3Vec, sl3Coord]
    simpa only [add_assoc] using (sl3_decomp X).symm
  conv_lhs => rw [← heq, map_sum]
  simp [Finsupp.single_apply]

private lemma sl3_killing_eq (X Y : g3) :
    killingForm ℂ g3 X Y = 6 * (X.1 * Y.1).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ sl3Basis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, sl3Basis_repr]
  have hX : X.1 1 1 = -X.1 0 0 - X.1 2 2 := by
    have := (mem_sl3_iff X.1).mp X.2; linear_combination this
  have hY : Y.1 1 1 = -Y.1 0 0 - Y.1 2 2 := by
    have := (mem_sl3_iff Y.1).mp Y.2; linear_combination this
  simp only [Fin.sum_univ_eight, sl3Basis, Module.Basis.coe_mk, sl3Vec, sl3Coord, sl3_lie_val,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
    bH1, bH2, bE1, bE2, bE12, bF1, bF2, bF12, eMat, Matrix.single_apply, Fin.isValue,
    fin3_ne.1, fin3_ne.2.1, fin3_ne.2.2.1, fin3_ne.2.2.2.1, fin3_ne.2.2.2.2.1, fin3_ne.2.2.2.2.2,
    and_self, and_false, false_and, if_true, if_false, hX, hY]
  ring

private instance instIsKillingG3 : LieAlgebra.IsKilling ℂ g3 := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro X hX
  change X = 0
  have hk : ∀ Y : g3, (X.1 * Y.1).trace = 0 := fun Y => by
    have h0 : killingForm ℂ g3 Y X = 0 :=
      ((⊤ : LieIdeal ℂ g3).mem_killingCompl.mp hX) Y trivial
    rw [sl3_killing_eq, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have e01 := hk bF1; have e10 := hk bE1
  have e12 := hk bF2; have e21 := hk bE2
  have e02 := hk bF12; have e20 := hk bE12
  have eh1 := hk bH1; have eh2 := hk bH2
  have htr := (mem_sl3_iff X.1).mp X.2
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    bH1, bH2, bE1, bE2, bE12, bF1, bF2, bF12, eMat] at e01 e10 e12 e21 e02 e20 eh1 eh2
  have e00 : X.1 0 0 = 0 := by linear_combination (2 * eh1 + eh2 + htr) / 3
  have e22 : X.1 2 2 = 0 := by linear_combination (-eh1 - 2 * eh2 + htr) / 3
  rw [sl3_decomp X, e00, e22, e01, e12, e02, e10, e21, e20]; simp

private lemma isDiag_mul_comm {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hk => by rw [hA hk.symm, zero_mul]) (by simp),
      Finset.sum_eq_single i (fun k _ hk => by rw [hB hk.symm, zero_mul]) (by simp), mul_comm]
  · rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hk => by rw [hA hk.symm, zero_mul]) (by simp),
      Finset.sum_eq_single i (fun k _ hk => by rw [hB hk.symm, zero_mul]) (by simp),
      hA hij, hB hij, mul_zero, mul_zero]

private def h3 : LieSubalgebra ℂ g3 where
  carrier := {X : g3 | X.1.IsDiag}
  add_mem' {X Y} hX hY i j hij := by simp [hX hij, hY hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} hX i j hij := by simp [hX hij]
  lie_mem' {X Y} hX hY := by
    have : ⁅X, Y⁆ = 0 := Subtype.ext (by
      change X.1 * Y.1 - Y.1 * X.1 = 0; rw [isDiag_mul_comm hX hY, sub_self])
    rw [this]; exact fun _ _ _ => rfl

private lemma h3_lie_zero (x y : h3) : ⁅x, y⁆ = 0 :=
  Subtype.ext <| Subtype.ext <| by
    change x.1.1 * y.1.1 - y.1.1 * x.1.1 = 0
    rw [isDiag_mul_comm x.2 y.2, sub_self]

private def cH1 : h3 :=
  ⟨bH1, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [bH1, eMat]⟩
private def cH2 : h3 :=
  ⟨bH2, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [bH2, eMat]⟩

private instance instCartanH3 : h3.IsCartanSubalgebra where
  nilpotent := by
    have : IsLieAbelian h3 := ⟨h3_lie_zero⟩
    infer_instance
  self_normalizing := by
    refine le_antisymm (fun X hX i j hij => ?_) h3.le_normalizer
    have h1 : ⁅cH1.1, X⁆.1 i j = 0 := (hX cH1) hij
    have h2 : ⁅cH2.1, X⁆.1 i j = 0 := (hX cH2) hij
    have hmul : ∀ H : h3, ⁅H.1, X⁆.1 i j = (H.1.1 i i - H.1.1 j j) * X.1 i j := fun H => by
      change (H.1.1 * X.1 - X.1 * H.1.1) i j = _
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [H.2 hk.symm, zero_mul]) (by simp),
        Finset.sum_eq_single j (fun k _ hk => by rw [H.2 hk, mul_zero]) (by simp)]
      ring
    rw [hmul cH1] at h1
    rw [hmul cH2] at h2
    have hne : cH1.1.1 i i - cH1.1.1 j j ≠ 0 ∨ cH2.1.1 i i - cH2.1.1 j j ≠ 0 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · left; simp [cH1, bH1, eMat]
      · left; simp [cH1, bH1, eMat]
      · left; simp [cH1, bH1, eMat]; norm_num
      · exact absurd rfl hij
      · right; simp [cH2, bH2, eMat]
      · left; simp [cH1, bH1, eMat]
      · right; simp [cH2, bH2, eMat]; norm_num
      · exact absurd rfl hij
    rcases hne with ha | hb
    · exact (mul_eq_zero.mp h1).resolve_left ha
    · exact (mul_eq_zero.mp h2).resolve_left hb

private def diagCoord (k : Fin 3) : Module.Dual ℂ h3 where
  toFun x := x.1.1 k k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def α1 : Module.Dual ℂ h3 := diagCoord 0 - diagCoord 1
private def α2 : Module.Dual ℂ h3 := diagCoord 1 - diagCoord 2
private def α12 : Module.Dual ℂ h3 := diagCoord 0 - diagCoord 2

private lemma α12_eq : α12 = α1 + α2 := by ext x; simp [α1, α2, α12, diagCoord]

private lemma h3_lie_offdiag (x : h3) (i j : Fin 3) (Y : g3) (hY : Y.1 = eMat i j) :
    ⁅x.1, Y⁆ = (diagCoord i x - diagCoord j x) • Y := by
  apply Subtype.ext
  ext p q
  change (x.1.1 * Y.1 - Y.1 * x.1.1) p q = (x.1.1 i i - x.1.1 j j) * Y.1 p q
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single p (fun k _ hk => by rw [x.2 hk.symm, zero_mul]) (by simp),
    Finset.sum_eq_single q (fun k _ hk => by rw [x.2 hk, mul_zero]) (by simp), hY]
  by_cases h : i = p ∧ j = q
  · rcases h with ⟨rfl, rfl⟩; ring
  · rw [eMat, Matrix.single_apply, if_neg h]; ring

private lemma offdiag_mem_genWt {χ : Module.Dual ℂ h3} {Y : g3}
    (hact : ∀ x : h3, ⁅x.1, Y⁆ = χ x • Y) :
    Y ∈ LieModule.genWeightSpace g3 χ := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  change ⁅x.1, Y⁆ - χ x • Y = 0
  exact sub_eq_zero.mpr (hact x)

private def rootFun : Fin 6 → Module.Dual ℂ h3
  | 0 => α1 | 1 => α2 | 2 => α12 | 3 => -α1 | 4 => -α2 | 5 => -α12

private def rootVec : Fin 6 → g3
  | 0 => bE1 | 1 => bE2 | 2 => bE12 | 3 => bF1 | 4 => bF2 | 5 => bF12

private lemma rootVec_act (k : Fin 6) (x : h3) :
    ⁅x.1, rootVec k⁆ = rootFun k x • rootVec k := by
  fin_cases k
  · exact h3_lie_offdiag x 0 1 bE1 rfl
  · exact h3_lie_offdiag x 1 2 bE2 rfl
  · exact h3_lie_offdiag x 0 2 bE12 rfl
  · simpa [rootFun, rootVec, α1, neg_sub] using h3_lie_offdiag x 1 0 bF1 rfl
  · simpa [rootFun, rootVec, α2, neg_sub] using h3_lie_offdiag x 2 1 bF2 rfl
  · simpa [rootFun, rootVec, α12, neg_sub] using h3_lie_offdiag x 2 0 bF12 rfl

private lemma rootVec_ne_zero (k : Fin 6) : rootVec k ≠ 0 := by
  fin_cases k <;> intro h
  · have := congr_arg (fun X : g3 => X.1 0 1) h; simp [rootVec, bE1, eMat] at this
  · have := congr_arg (fun X : g3 => X.1 1 2) h; simp [rootVec, bE2, eMat] at this
  · have := congr_arg (fun X : g3 => X.1 0 2) h; simp [rootVec, bE12, eMat] at this
  · have := congr_arg (fun X : g3 => X.1 1 0) h; simp [rootVec, bF1, eMat] at this
  · have := congr_arg (fun X : g3 => X.1 2 1) h; simp [rootVec, bF2, eMat] at this
  · have := congr_arg (fun X : g3 => X.1 2 0) h; simp [rootVec, bF12, eMat] at this

@[simp] private lemma diagCoord_apply (i : Fin 3) (x : h3) : diagCoord i x = x.1.1 i i := rfl

private lemma rootFun_eval (k : Fin 6) :
    (rootFun k cH1, rootFun k cH2) =
      match k with
      | 0 => (2, -1) | 1 => (-1, 2) | 2 => (1, 1)
      | 3 => (-2, 1) | 4 => (1, -2) | 5 => (-1, -1) := by
  fin_cases k <;> refine Prod.ext ?_ ?_ <;>
    (simp [rootFun, α1, α2, α12, cH1, cH2, bH1, bH2, eMat]; try norm_num)

private lemma rootFun_ne_zero (k : Fin 6) : (rootFun k : h3 → ℂ) ≠ 0 := by
  intro h
  have h1 : rootFun k cH1 = 0 := congr_fun h cH1
  have hev := congr_arg Prod.fst (rootFun_eval k)
  rw [h1] at hev
  fin_cases k <;> norm_num at hev

private lemma rootFun_injective : Function.Injective rootFun := by
  intro i j hij
  have heq := (rootFun_eval i).symm.trans (hij ▸ rootFun_eval j)
  have h1 := congr_arg Prod.fst heq
  have h2 := congr_arg Prod.snd heq
  fin_cases i <;> fin_cases j <;> (try rfl) <;>
    (simp only at h1 h2; (try norm_num at h1); (try norm_num at h2))

private lemma genWeightSpace_eq_of_root (χ : h3 → ℂ) (X : g3)
    (hX : X ∈ LieModule.genWeightSpace g3 χ) :
    (χ ≠ 0 → X.1 0 0 = 0 ∧ X.1 1 1 = 0 ∧ X.1 2 2 = 0) ∧
    (χ ≠ rootFun 0 → X.1 0 1 = 0) ∧ (χ ≠ rootFun 1 → X.1 1 2 = 0) ∧
    (χ ≠ rootFun 2 → X.1 0 2 = 0) ∧ (χ ≠ rootFun 3 → X.1 1 0 = 0) ∧
    (χ ≠ rootFun 4 → X.1 2 1 = 0) ∧ (χ ≠ rootFun 5 → X.1 2 0 = 0) := by
  have hpow : ∀ (x : h3) (i j : Fin 3) (n : ℕ),
      (((LieModule.toEnd ℂ h3 g3 x - χ x • 1) ^ n) X).1 i j =
        (diagCoord i x - diagCoord j x - χ x) ^ n * X.1 i j := by
    intro x i j n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        set Y := ((LieModule.toEnd ℂ h3 g3 x - χ x • 1) ^ n) X
        have hstep : ((LieModule.toEnd ℂ h3 g3 x - χ x • 1) Y).1 i j =
            (diagCoord i x - diagCoord j x - χ x) * Y.1 i j := by
          change (x.1.1 * Y.1 - Y.1 * x.1.1 - χ x • Y.1) i j = _
          have hd := x.2
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, diagCoord,
              hd fin3_ne.1, hd fin3_ne.2.1, hd fin3_ne.2.2.1,
              hd fin3_ne.2.2.2.1, hd fin3_ne.2.2.2.2.1, hd fin3_ne.2.2.2.2.2] <;> ring
        rw [hstep, ih, pow_succ', mul_assoc]
  have hkill : ∀ i j : Fin 3, (∃ x : h3, diagCoord i x - diagCoord j x ≠ χ x) → X.1 i j = 0 := by
    rintro i j ⟨x, hx⟩
    obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace g3 χ X).mp hX x
    have h0 : (((LieModule.toEnd ℂ h3 g3 x - χ x • 1) ^ n) X).1 i j = 0 := by rw [hn]; rfl
    rw [hpow x i j n] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (sub_ne_zero.mpr hx))
  have hne_fn : ∀ f : h3 → ℂ, χ ≠ f → ∃ x : h3, f x ≠ χ x := fun f hf => by
    by_contra h; push Not at h; exact hf (funext fun x => (h x).symm)
  refine ⟨fun h0 => ?_, fun h => hkill 0 1 (hne_fn _ h), fun h => hkill 1 2 (hne_fn _ h),
    fun h => hkill 0 2 (hne_fn _ h), fun h => hkill 1 0 (by
      obtain ⟨x, hx⟩ := hne_fn _ h; exact ⟨x, by simpa [rootFun, α1, neg_sub] using hx⟩),
    fun h => hkill 2 1 (by
      obtain ⟨x, hx⟩ := hne_fn _ h; exact ⟨x, by simpa [rootFun, α2, neg_sub] using hx⟩),
    fun h => hkill 2 0 (by
      obtain ⟨x, hx⟩ := hne_fn _ h; exact ⟨x, by simpa [rootFun, α12, neg_sub] using hx⟩)⟩
  obtain ⟨x, hx⟩ := hne_fn 0 h0
  exact ⟨hkill 0 0 ⟨x, by simpa using hx⟩, hkill 1 1 ⟨x, by simpa using hx⟩,
    hkill 2 2 ⟨x, by simpa using hx⟩⟩

private lemma rootSpace_eq_span (k : Fin 6) :
    (LieModule.genWeightSpace g3 (rootFun k)).toSubmodule = Submodule.span ℂ {rootVec k} := by
  refine le_antisymm (fun X hX => ?_) ?_
  · have h := genWeightSpace_eq_of_root (rootFun k) X hX
    have hd := h.1 (rootFun_ne_zero k)
    have hne : ∀ j : Fin 6, k ≠ j → (rootFun k : h3 → ℂ) ≠ rootFun j := fun j hkj heq =>
      hkj (rootFun_injective (LinearMap.ext (congr_fun heq)))
    rw [sl3_decomp X, hd.1, hd.2.2, zero_smul, neg_zero, zero_smul, Submodule.mem_span_singleton]
    have z := fun (j : Fin 6) (hkj : k ≠ j) => hne j hkj
    fin_cases k
    · exact ⟨X.1 0 1, by
        rw [h.2.2.1 (z 1 (by intro e; cases e)), h.2.2.2.1 (z 2 (by intro e; cases e)),
          h.2.2.2.2.1 (z 3 (by intro e; cases e)), h.2.2.2.2.2.1 (z 4 (by intro e; cases e)),
          h.2.2.2.2.2.2 (z 5 (by intro e; cases e))]; simp [rootVec]⟩
    · exact ⟨X.1 1 2, by
        rw [h.2.1 (z 0 (by intro e; cases e)), h.2.2.2.1 (z 2 (by intro e; cases e)),
          h.2.2.2.2.1 (z 3 (by intro e; cases e)), h.2.2.2.2.2.1 (z 4 (by intro e; cases e)),
          h.2.2.2.2.2.2 (z 5 (by intro e; cases e))]; simp [rootVec]⟩
    · exact ⟨X.1 0 2, by
        rw [h.2.1 (z 0 (by intro e; cases e)), h.2.2.1 (z 1 (by intro e; cases e)),
          h.2.2.2.2.1 (z 3 (by intro e; cases e)), h.2.2.2.2.2.1 (z 4 (by intro e; cases e)),
          h.2.2.2.2.2.2 (z 5 (by intro e; cases e))]; simp [rootVec]⟩
    · exact ⟨X.1 1 0, by
        rw [h.2.1 (z 0 (by intro e; cases e)), h.2.2.1 (z 1 (by intro e; cases e)),
          h.2.2.2.1 (z 2 (by intro e; cases e)), h.2.2.2.2.2.1 (z 4 (by intro e; cases e)),
          h.2.2.2.2.2.2 (z 5 (by intro e; cases e))]; simp [rootVec]⟩
    · exact ⟨X.1 2 1, by
        rw [h.2.1 (z 0 (by intro e; cases e)), h.2.2.1 (z 1 (by intro e; cases e)),
          h.2.2.2.1 (z 2 (by intro e; cases e)), h.2.2.2.2.1 (z 3 (by intro e; cases e)),
          h.2.2.2.2.2.2 (z 5 (by intro e; cases e))]; simp [rootVec]⟩
    · exact ⟨X.1 2 0, by
        rw [h.2.1 (z 0 (by intro e; cases e)), h.2.2.1 (z 1 (by intro e; cases e)),
          h.2.2.2.1 (z 2 (by intro e; cases e)), h.2.2.2.2.1 (z 3 (by intro e; cases e)),
          h.2.2.2.2.2.1 (z 4 (by intro e; cases e))]; simp [rootVec]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact offdiag_mem_genWt (rootVec_act k)

private def mkRoot (k : Fin 6) : h3.root :=
  ⟨⟨rootFun k, fun hbot => by
      have hmem : rootVec k ∈ LieModule.genWeightSpace g3 (rootFun k) :=
        offdiag_mem_genWt (rootVec_act k)
      rw [hbot] at hmem; exact rootVec_ne_zero k hmem⟩,
   by
    simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h0 => rootFun_ne_zero k h0⟩

private lemma mkRoot_apply (k : Fin 6) (x : h3) : (mkRoot k).1 x = rootFun k x := rfl

private lemma mkRoot_equiv : Function.Bijective mkRoot := by
  refine ⟨fun i j hij => rootFun_injective (LinearMap.ext fun x =>
    congr_fun (congr_arg (fun r : h3.root => (r.1 : h3 → ℂ)) hij) x), fun r => ?_⟩
  have hnz : (r.1 : h3 → ℂ) ≠ 0 := by
    have hr := r.2
    simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact fun h0 => hr h0
  by_contra hnot; push Not at hnot
  have hne : ∀ k : Fin 6, (r.1 : h3 → ℂ) ≠ rootFun k := fun k heq =>
    hnot k (Subtype.ext (LieModule.Weight.ext fun x => (congr_fun heq x).symm))
  refine LieModule.Weight.genWeightSpace_ne_bot (R := ℂ) (L := h3) (M := g3) r.1 ?_
  rw [eq_bot_iff]
  intro X hX
  have h := genWeightSpace_eq_of_root r.1 X hX
  have hd := h.1 hnz
  change X ∈ (⊥ : LieSubmodule ℂ h3 g3)
  suffices X = 0 by rw [this]; exact zero_mem _
  rw [sl3_decomp X, hd.1, hd.2.2, h.2.1 (hne 0), h.2.2.1 (hne 1), h.2.2.2.1 (hne 2),
    h.2.2.2.2.1 (hne 3), h.2.2.2.2.2.1 (hne 4), h.2.2.2.2.2.2 (hne 5)]; simp

private lemma mkRoot_coe (k : Fin 6) : ((mkRoot k : h3.root) : Module.Dual ℂ h3) = rootFun k := by
  ext x; exact rfl

private def corootVec : Fin 6 → h3
  | 0 => cH1 | 1 => cH2 | 2 => cH1 + cH2
  | 3 => -cH1 | 4 => -cH2 | 5 => -(cH1 + cH2)

private lemma coroot_mkRoot (k : Fin 6) :
    LieAlgebra.IsKilling.coroot (mkRoot k).1 = corootVec k := by
  symm
  refine LieAlgebra.IsKilling.eq_coroot_of_mem_corootSpace_of_two (mkRoot k).1 ?_ ?_
  · rw [LieAlgebra.mem_corootSpace]
    let opp : Fin 6 := match k with
      | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
    have hopp : -(mkRoot k).1 = (rootFun opp : h3 → ℂ) := by
      funext x; change -(rootFun k x) = rootFun opp x
      fin_cases k <;> simp [opp, rootFun]
    refine Submodule.subset_span ⟨rootVec k, offdiag_mem_genWt (rootVec_act k),
      rootVec opp, ?_, ?_⟩
    · rw [hopp]; exact offdiag_mem_genWt (rootVec_act opp)
    · apply Subtype.ext
      fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [opp, rootVec, corootVec, cH1, cH2, bH1, bH2, bE1, bE2, bE12, bF1, bF2, bF12,
          Ring.lie_def, eMat]
  · rw [mkRoot_apply]
    obtain ⟨ha1, ha2, hb1, hb2⟩ := α12_cH_aux
    fin_cases k
    · exact ha1
    · exact hb2
    · simp only [rootFun, corootVec, α12_eq, LinearMap.add_apply, map_add, ha1, ha2, hb1, hb2]
      norm_num
    · simp only [rootFun, corootVec, LinearMap.neg_apply, map_neg, ha1, neg_neg]
    · simp only [rootFun, corootVec, LinearMap.neg_apply, map_neg, hb2, neg_neg]
    · simp only [rootFun, corootVec, α12_eq, LinearMap.neg_apply, LinearMap.add_apply,
        map_neg, map_add, ha1, ha2, hb1, hb2]; norm_num
where
  α12_cH_aux : α1 cH1 = 2 ∧ α1 cH2 = -1 ∧ α2 cH1 = -1 ∧ α2 cH2 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [α1, cH1, bH1, eMat]; norm_num
    · simp [α1, cH2, bH2, eMat]
    · simp [α2, cH1, bH1, eMat]
    · simp [α2, cH2, bH2, eMat]; norm_num

/-! ### Section 3: Base `Δ3`, Weyl group `S_3`, nonempty parabolic `I3 = {α1}`, and weights -/

private abbrev Φ3 := LieAlgebra.IsKilling.rootSystem h3

private lemma Φ3_root (k : Fin 6) : Φ3.root (mkRoot k) = rootFun k := mkRoot_coe k
private lemma Φ3_coroot (k : Fin 6) : Φ3.coroot (mkRoot k) = corootVec k := coroot_mkRoot k

private def Δ3 : Φ3.Base where
  support := {mkRoot 0, mkRoot 1}
  linearIndepOn_root := by
    rw [linearIndepOn_iff']
    intro s c hs hc i hi
    have h01 : mkRoot 0 ≠ mkRoot 1 := fun h => by cases mkRoot_equiv.1 h
    have hsum : (if mkRoot 0 ∈ s then c (mkRoot 0) else 0) • α1 +
        (if mkRoot 1 ∈ s then c (mkRoot 1) else 0) • α2 = 0 := by
      have := Finset.sum_subset hs (f := fun j => if j ∈ s then c j • Φ3.root j else 0)
        (fun j _ hj => if_neg hj)
      rw [Finset.sum_congr rfl (fun j hj => if_pos hj), hc, Finset.sum_pair h01] at this
      rw [Φ3_root 0, Φ3_root 1] at this
      simpa [rootFun, ite_smul] using this.symm
    set a := if mkRoot 0 ∈ s then c (mkRoot 0) else 0
    set b := if mkRoot 1 ∈ s then c (mkRoot 1) else 0
    have h1 : 2 * a - b = 0 := by
      have := congr_arg (fun f : Module.Dual ℂ h3 => f cH1) hsum
      simp [α1, α2, diagCoord_apply, cH1, bH1, eMat] at this; linear_combination this
    have h2 : -a + 2 * b = 0 := by
      have := congr_arg (fun f : Module.Dual ℂ h3 => f cH2) hsum
      simp [α1, α2, diagCoord_apply, cH2, bH2, eMat] at this; linear_combination this
    have ha : a = 0 := by linear_combination (2 * h1 + h2) / 3
    have hb : b = 0 := by linear_combination (h1 + 2 * h2) / 3
    rcases Finset.mem_insert.mp (hs hi) with rfl | h1'
    · simpa [a, hi] using ha
    · rcases Finset.mem_singleton.mp h1' with rfl; simpa [b, hi] using hb
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']
    intro s c hs hc i hi
    have h01 : mkRoot 0 ≠ mkRoot 1 := fun h => by cases mkRoot_equiv.1 h
    have hsum : (if mkRoot 0 ∈ s then c (mkRoot 0) else 0) • cH1 +
        (if mkRoot 1 ∈ s then c (mkRoot 1) else 0) • cH2 = 0 := by
      have := Finset.sum_subset hs (f := fun j => if j ∈ s then c j • Φ3.coroot j else 0)
        (fun j _ hj => if_neg hj)
      rw [Finset.sum_congr rfl (fun j hj => if_pos hj), hc, Finset.sum_pair h01] at this
      rw [Φ3_coroot 0, Φ3_coroot 1] at this
      simpa [corootVec, ite_smul] using this.symm
    set a := if mkRoot 0 ∈ s then c (mkRoot 0) else 0
    set b := if mkRoot 1 ∈ s then c (mkRoot 1) else 0
    have ha : a = 0 := by
      have := congr_arg (fun x : h3 => x.1.1 0 0) hsum; simpa [cH1, cH2, bH1, bH2, eMat] using this
    have hb : b = 0 := by
      have := congr_arg (fun x : h3 => x.1.1 2 2) hsum; simpa [cH1, cH2, bH1, bH2, eMat] using this
    rcases Finset.mem_insert.mp (hs hi) with rfl | h1'
    · simpa [a, hi] using ha
    · rcases Finset.mem_singleton.mp h1' with rfl; simpa [b, hi] using hb
  root_mem_or_neg_mem r := by
    obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
    have h0 : α1 ∈ AddSubmonoid.closure (Φ3.root '' ({mkRoot 0, mkRoot 1} : Finset h3.root)) :=
      AddSubmonoid.subset_closure ⟨mkRoot 0, by simp, Φ3_root 0⟩
    have h1 : α2 ∈ AddSubmonoid.closure (Φ3.root '' ({mkRoot 0, mkRoot 1} : Finset h3.root)) :=
      AddSubmonoid.subset_closure ⟨mkRoot 1, by simp, Φ3_root 1⟩
    rw [Φ3_root k]
    fin_cases k
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl (by dsimp [rootFun]; rw [α12_eq]; exact add_mem h0 h1)
    · exact Or.inr (by dsimp [rootFun]; rw [neg_neg]; exact h0)
    · exact Or.inr (by dsimp [rootFun]; rw [neg_neg]; exact h1)
    · exact Or.inr (by dsimp [rootFun]; rw [neg_neg, α12_eq]; exact add_mem h0 h1)
  coroot_mem_or_neg_mem r := by
    obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
    have h0 : cH1 ∈ AddSubmonoid.closure (Φ3.coroot '' ({mkRoot 0, mkRoot 1} : Finset h3.root)) :=
      AddSubmonoid.subset_closure ⟨mkRoot 0, by simp, Φ3_coroot 0⟩
    have h1 : cH2 ∈ AddSubmonoid.closure (Φ3.coroot '' ({mkRoot 0, mkRoot 1} : Finset h3.root)) :=
      AddSubmonoid.subset_closure ⟨mkRoot 1, by simp, Φ3_coroot 1⟩
    rw [Φ3_coroot k]
    fin_cases k
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl (add_mem h0 h1)
    · exact Or.inr (by dsimp [corootVec]; rw [neg_neg]; exact h0)
    · exact Or.inr (by dsimp [corootVec]; rw [neg_neg]; exact h1)
    · exact Or.inr (by dsimp [corootVec]; rw [neg_neg]; exact add_mem h0 h1)

private lemma Δ3_isPos_iff (k : Fin 6) :
    Δ3.IsPos (mkRoot k) ↔ k = 0 ∨ k = 1 ∨ k = 2 := by
  have hp0 : Δ3.IsPos (mkRoot 0) := Δ3.isPos_of_mem_support (by simp [Δ3])
  have hp1 : Δ3.IsPos (mkRoot 1) := Δ3.isPos_of_mem_support (by simp [Δ3])
  have hp2 : Δ3.IsPos (mkRoot 2) :=
    RootPairing.Base.IsPos.add hp0 hp1 (by
      change Φ3.root (mkRoot 2) = Φ3.root (mkRoot 0) + Φ3.root (mkRoot 1)
      rw [Φ3_root, Φ3_root, Φ3_root]; exact α12_eq)
  have hnot : ∀ i j : Fin 6, Δ3.IsPos (mkRoot i) → rootFun j = -rootFun i →
      ¬ Δ3.IsPos (mkRoot j) := by
    intro i j hpi hneg hpj
    let := Φ3.indexNeg
    have heq : mkRoot j = -mkRoot i := Φ3.root.injective (by
      rw [Φ3.indexNeg_neg, Φ3.root_reflectionPerm, Φ3.reflection_apply_self,
        Φ3_root, Φ3_root, hneg])
    rw [heq, RootPairing.Base.IsPos.neg_iff_not] at hpj
    exact hpj hpi
  fin_cases k
  · simp [hp0]
  · simp [hp1]
  · simp [hp2]
  · simp [hnot 0 3 hp0 rfl]
  · simp [hnot 1 4 hp1 rfl]
  · simp [hnot 2 5 hp2 rfl]

private lemma rho3_eq : halfSumPosRoots h3 Δ3 = α1 + α2 := by
  dsimp only [halfSumPosRoots]
  have hsum : (∑ r : h3.root, if Δ3.IsPos r then (r : Module.Dual ℂ h3) else 0) =
      ∑ k : Fin 6, if Δ3.IsPos (mkRoot k) then rootFun k else 0 :=
    (Fintype.sum_bijective mkRoot mkRoot_equiv _ _ fun k => by rw [mkRoot_coe]).symm
  rw [hsum]
  simp only [Fin.sum_univ_six, Δ3_isPos_iff, rootFun, α12_eq]
  ext x
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    Fin.isValue, true_or, or_true, if_true]
  have h30 : ¬ ((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2) := by
    rintro (h | h | h) <;> cases h
  have h40 : ¬ ((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2) := by
    rintro (h | h | h) <;> cases h
  have h50 : ¬ ((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2) := by
    rintro (h | h | h) <;> cases h
  simp only [h30, h40, h50, if_false, LinearMap.zero_apply]
  ring

private def μ3 : Module.Dual ℂ h3 := -(2 : ℂ) • (α1 + α2)

private lemma α12_cH :
    α1 cH1 = 2 ∧ α1 cH2 = -1 ∧ α2 cH1 = -1 ∧ α2 cH2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [α1, α2, cH1, cH2, bH1, bH2, eMat]; try norm_num)

private lemma μ3_antidominant : IsAntidominantWeight h3 Δ3 μ3 := by
  have hshift : μ3 + halfSumPosRoots h3 Δ3 = -(α1 + α2) := by
    rw [rho3_eq]; dsimp only [μ3]; ext x; simp; ring
  obtain ⟨ha1, ha2, hb1, hb2⟩ := α12_cH
  refine ⟨fun r => ?_, fun r hr => ?_⟩
  · obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
    rw [coroot_mkRoot]
    fin_cases k
    · exact ⟨-2, by simp [μ3, corootVec, ha1, hb1]; norm_num⟩
    · exact ⟨-2, by simp [μ3, corootVec, ha2, hb2]; norm_num⟩
    · exact ⟨-4, by simp [μ3, corootVec, ha1, ha2, hb1, hb2]; norm_num⟩
    · exact ⟨2, by simp [μ3, corootVec, ha1, hb1]; norm_num⟩
    · exact ⟨2, by simp [μ3, corootVec, ha2, hb2]; norm_num⟩
    · exact ⟨4, by simp [μ3, corootVec, ha1, ha2, hb1, hb2]; norm_num⟩
  · obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
    rw [coroot_mkRoot, hshift]
    rcases (Δ3_isPos_iff k).mp hr with rfl | rfl | rfl
    · exact ⟨-1, by omega, by simp [corootVec, ha1, hb1]; norm_num⟩
    · exact ⟨-1, by omega, by simp [corootVec, ha2, hb2]; norm_num⟩
    · exact ⟨-2, by omega, by simp [corootVec, ha1, ha2, hb1, hb2]; norm_num⟩

private abbrev W3 := Φ3.weylGroup
private def ws1 : W3 := RootPairing.weylGroup.ofIdx Φ3 (mkRoot 0)
private def ws2 : W3 := RootPairing.weylGroup.ofIdx Φ3 (mkRoot 1)

private lemma ws_smul (f : Module.Dual ℂ h3) :
    ws1 • f = f - f cH1 • α1 ∧ ws2 • f = f - f cH2 • α2 := by
  constructor
  · change Φ3.reflection (mkRoot 0) f = _
    rw [RootPairing.reflection_apply, Φ3_root]
    have hc : (Φ3.coroot' (mkRoot 0)) f = f cH1 := by
      change f (Φ3.coroot (mkRoot 0)) = f cH1; rw [Φ3_coroot]; rfl
    rw [hc]; rfl
  · change Φ3.reflection (mkRoot 1) f = _
    rw [RootPairing.reflection_apply, Φ3_root]
    have hc : (Φ3.coroot' (mkRoot 1)) f = f cH2 := by
      change f (Φ3.coroot (mkRoot 1)) = f cH2; rw [Φ3_coroot]; rfl
    rw [hc]; rfl

private lemma ws_actions :
    ws1 • α1 = -α1 ∧ ws1 • α2 = α1 + α2 ∧
    ws2 • α1 = α1 + α2 ∧ ws2 • α2 = -α2 := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := α12_cH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(ws_smul α1).1, ha1]; ext x; simp; ring
  · rw [(ws_smul α2).1, hb1]; ext x; simp; ring
  · rw [(ws_smul α1).2, ha2]; ext x; simp
  · rw [(ws_smul α2).2, hb2]; ext x; simp; ring

private lemma dual_h3_decomp (f : Module.Dual ℂ h3) :
    f = ((2 * f cH1 + f cH2) / 3) • α1 + ((f cH1 + 2 * f cH2) / 3) • α2 := by
  ext x
  have htr : x.1.1 0 0 + x.1.1 1 1 + x.1.1 2 2 = 0 := (mem_sl3_iff x.1.1).mp x.1.2
  have hx : x = x.1.1 0 0 • cH1 + (-x.1.1 2 2) • cH2 := by
    apply Subtype.ext
    have hd := x.2
    change x.1 = x.1.1 0 0 • bH1 + (-x.1.1 2 2) • bH2
    conv_lhs => rw [sl3_decomp x.1]
    rw [hd fin3_ne.1, hd fin3_ne.2.2.2.1, hd fin3_ne.2.1,
      hd fin3_ne.2.2.1, hd fin3_ne.2.2.2.2.2, hd fin3_ne.2.2.2.2.1]
    simp only [zero_smul, add_zero]
  have hlhs : f x = x.1.1 0 0 * f cH1 - x.1.1 2 2 * f cH2 := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  rw [hlhs]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, α1, α2, diagCoord_apply]
  linear_combination ((f cH1 - f cH2) / 3) * htr

private lemma w3_ext {u v : W3}
    (h1 : u.1.weightMap α1 = v.1.weightMap α1)
    (h2 : u.1.weightMap α2 = v.1.weightMap α2) : u = v := by
  have hlin : u.1.weightMap = v.1.weightMap := LinearMap.ext fun f => by
    rw [dual_h3_decomp f, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]
  exact Subtype.ext (RootPairing.Equiv.weightHom_injective Φ3
    (LinearEquiv.ext fun f => congr_arg (fun L => L f) hlin))

private lemma ws_wmap :
    ws1.1.weightMap α1 = -α1 ∧ ws1.1.weightMap α2 = α1 + α2 ∧
    ws2.1.weightMap α1 = α1 + α2 ∧ ws2.1.weightMap α2 = -α2 :=
  ws_actions

private lemma wmap_mul (u v : W3) (f : Module.Dual ℂ h3) :
    (u * v).1.weightMap f = u.1.weightMap (v.1.weightMap f) := rfl

private lemma wmap_one (f : Module.Dual ℂ h3) :
    (1 : W3).1.weightMap f = f := rfl

private lemma ws1_sq : ws1 * ws1 = 1 :=
  w3_ext
    (by rw [wmap_mul, ws_wmap.1, map_neg, ws_wmap.1, neg_neg, wmap_one])
    (by rw [wmap_mul, ws_wmap.2.1, map_add, ws_wmap.1, ws_wmap.2.1, wmap_one]; abel)

private lemma ws2_sq : ws2 * ws2 = 1 :=
  w3_ext
    (by rw [wmap_mul, ws_wmap.2.2.1, map_add, ws_wmap.2.2.1, ws_wmap.2.2.2, wmap_one]; abel)
    (by rw [wmap_mul, ws_wmap.2.2.2, map_neg, ws_wmap.2.2.2, neg_neg, wmap_one])

private lemma simpleRefls_eq : simpleRefls h3 Δ3 = {ws1, ws2} := by
  ext s; simp [simpleRefls, Δ3, ws1, ws2]

private def w3Ev (w : W3) : ℂ × ℂ :=
  ((w.1.weightMap (α1 + α2)) cH1, (w.1.weightMap (α1 + α2)) cH2)

private lemma w3Ev_vals :
    w3Ev 1 = (1, 1) ∧ w3Ev ws1 = (-1, 2) ∧ w3Ev ws2 = (2, -1) ∧
    w3Ev (ws1 * ws2) = (-2, 1) ∧ w3Ev (ws2 * ws1) = (1, -2) ∧
    w3Ev (ws1 * ws2 * ws1) = (-1, -1) := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := α12_cH
  obtain ⟨s1a, s1b, s2a, s2b⟩ := ws_wmap
  have r1 : ws1.1.weightMap (α1 + α2) = α2 := by rw [map_add, s1a, s1b]; abel
  have r2 : ws2.1.weightMap (α1 + α2) = α1 := by rw [map_add, s2a, s2b]; abel
  have r12 : (ws1 * ws2).1.weightMap (α1 + α2) = -α1 := by rw [wmap_mul, r2, s1a]
  have r21 : (ws2 * ws1).1.weightMap (α1 + α2) = -α2 := by rw [wmap_mul, r1, s2b]
  have r0 : (ws1 * ws2 * ws1).1.weightMap (α1 + α2) = -(α1 + α2) := by
    rw [mul_assoc, wmap_mul, r21, map_neg, s1b]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_,
    Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    (simp only [w3Ev, wmap_one, r1, r2, r12, r21, r0,
      LinearMap.neg_apply, LinearMap.add_apply, ha1, ha2, hb1, hb2]; try norm_num)

private lemma w3_ne_of_ev {u v : W3} {p q : ℂ × ℂ}
    (hu : w3Ev u = p) (hv : w3Ev v = q) (hpq : p ≠ q) : u ≠ v :=
  fun h => hpq (hu.symm.trans ((congr_arg w3Ev h).trans hv))

private lemma weylLength_eq {w : W3} {k : ℕ}
    (hex : ∃ l : List W3, (∀ s ∈ l, s ∈ simpleRefls h3 Δ3) ∧ l.prod = w ∧ l.length = k)
    (hmin : ∀ l : List W3, (∀ s ∈ l, s ∈ simpleRefls h3 Δ3) → l.length < k → l.prod ≠ w) :
    weylLength h3 Δ3 w = k := by
  refine le_antisymm (Nat.sInf_le hex) (le_csInf ⟨k, hex⟩ ?_)
  rintro m ⟨l, hl, rfl, rfl⟩
  by_contra hlt; push Not at hlt
  exact hmin l hl hlt rfl

private lemma w3_short_prod (l : List W3) (hl : ∀ s ∈ l, s ∈ simpleRefls h3 Δ3) :
    (l.length = 0 → l.prod = 1) ∧
    (l.length = 1 → l.prod = ws1 ∨ l.prod = ws2) ∧
    (l.length = 2 → l.prod = 1 ∨ l.prod = ws1 * ws2 ∨ l.prod = ws2 * ws1) := by
  have hcase : ∀ s, s ∈ simpleRefls h3 Δ3 → s = ws1 ∨ s = ws2 := by
    intro s hs; rwa [simpleRefls_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  refine ⟨fun h0 => by rw [List.eq_nil_of_length_eq_zero h0]; rfl, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hcase a (hl a List.mem_cons_self)
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2
    have ha := hcase a (hl a List.mem_cons_self)
    have hb := hcase b (hl b (List.mem_cons_of_mem a List.mem_cons_self))
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl ws1_sq
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ws2_sq

private lemma pne {a b c d : ℂ} (h : a ≠ c ∨ b ≠ d) : (a, b) ≠ (c, d) := by
  rintro heq
  rcases h with h1 | h2
  · exact h1 (congr_arg Prod.fst heq)
  · exact h2 (congr_arg Prod.snd heq)

private lemma w3_len_one : weylLength h3 Δ3 1 = 0 :=
  weylLength_eq ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩ fun _ _ h => by omega

private lemma w3_len_ws1 : weylLength h3 Δ3 ws1 = 1 :=
  weylLength_eq ⟨[ws1], fun _ hs => by
      rw [simpleRefls_eq]; simp only [List.mem_singleton] at hs; exact Set.mem_insert_iff.mpr (Or.inl hs),
    mul_one ws1, rfl⟩ fun l hl h => by
    rw [(w3_short_prod l hl).1 (by omega)]
    exact w3_ne_of_ev w3Ev_vals.1 w3Ev_vals.2.1 (pne (Or.inl (by norm_num)))

private lemma w3_len_ws2 : weylLength h3 Δ3 ws2 = 1 :=
  weylLength_eq ⟨[ws2], fun _ hs => by
      rw [simpleRefls_eq]; simp only [List.mem_singleton] at hs; exact Set.mem_insert_iff.mpr (Or.inr hs),
    mul_one ws2, rfl⟩ fun l hl h => by
    rw [(w3_short_prod l hl).1 (by omega)]
    exact w3_ne_of_ev w3Ev_vals.1 w3Ev_vals.2.2.1 (pne (Or.inl (by norm_num)))

private lemma w3_len_ws12 : weylLength h3 Δ3 (ws1 * ws2) = 2 :=
  weylLength_eq ⟨[ws1, ws2], fun s hs => by
      rw [simpleRefls_eq]; simpa using hs,
    by simp only [List.prod_cons, List.prod_nil, mul_one], rfl⟩ fun l hl h => by
    obtain ⟨v0, v1, v2, v12, _, _⟩ := w3Ev_vals
    rcases (show l.length = 0 ∨ l.length = 1 by omega) with h0 | h1
    · rw [(w3_short_prod l hl).1 h0]; exact w3_ne_of_ev v0 v12 (pne (Or.inl (by norm_num)))
    · rcases (w3_short_prod l hl).2.1 h1 with hp | hp <;> rw [hp]
      · exact w3_ne_of_ev v1 v12 (pne (Or.inl (by norm_num)))
      · exact w3_ne_of_ev v2 v12 (pne (Or.inl (by norm_num)))

private lemma w3_len_ws21 : weylLength h3 Δ3 (ws2 * ws1) = 2 :=
  weylLength_eq ⟨[ws2, ws1], fun s hs => by
      rw [simpleRefls_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.symm,
    by simp only [List.prod_cons, List.prod_nil, mul_one], rfl⟩ fun l hl h => by
    obtain ⟨v0, v1, v2, _, v21, _⟩ := w3Ev_vals
    rcases (show l.length = 0 ∨ l.length = 1 by omega) with h0 | h1
    · rw [(w3_short_prod l hl).1 h0]; exact w3_ne_of_ev v0 v21 (pne (Or.inr (by norm_num)))
    · rcases (w3_short_prod l hl).2.1 h1 with hp | hp <;> rw [hp]
      · exact w3_ne_of_ev v1 v21 (pne (Or.inl (by norm_num)))
      · exact w3_ne_of_ev v2 v21 (pne (Or.inl (by norm_num)))

private lemma w3_short_ne_w0 (l : List (LieAlgebra.IsKilling.rootSystem h3).weylGroup)
    (hl : ∀ s ∈ l, s ∈ simpleRefls h3 Δ3) (h : l.length < 3) :
    l.prod ≠ ws1 * ws2 * ws1 := by
  obtain ⟨v0, v1, v2, v12, v21, v3⟩ := w3Ev_vals
  intro heq
  have hev : w3Ev l.prod = (-1, -1) := (congr_arg w3Ev heq).trans v3
  have hs := w3_short_prod l hl
  rcases (show l.length = 0 ∨ l.length = 1 ∨ l.length = 2 by omega) with h0 | h1 | h2
  · exact pne (Or.inl (by norm_num)) (((congr_arg w3Ev (hs.1 h0)).symm.trans hev).symm.trans v0)
  · rcases hs.2.1 h1 with hp | hp
    · exact pne (Or.inr (by norm_num)) (((congr_arg w3Ev hp).symm.trans hev).symm.trans v1)
    · exact pne (Or.inl (by norm_num)) (((congr_arg w3Ev hp).symm.trans hev).symm.trans v2)
  · rcases hs.2.2 h2 with hp | hp | hp
    · exact pne (Or.inl (by norm_num)) (((congr_arg w3Ev hp).symm.trans hev).symm.trans v0)
    · exact pne (Or.inl (by norm_num)) (((congr_arg w3Ev hp).symm.trans hev).symm.trans v12)
    · exact pne (Or.inl (by norm_num)) (((congr_arg w3Ev hp).symm.trans hev).symm.trans v21)

private lemma w3_len_w0 : weylLength h3 Δ3 (ws1 * ws2 * ws1) = 3 := by
  have hlist : ∀ s ∈ [ws1, ws2, ws1], s ∈ simpleRefls h3 Δ3 := fun s hs => by
    rw [simpleRefls_eq]
    rcases List.mem_cons.mp hs with rfl | hs1
    · exact Set.mem_insert ws1 _
    · rcases List.mem_cons.mp hs1 with rfl | hs2
      · exact Set.mem_insert_of_mem ws1 rfl
      · rcases List.mem_cons.mp hs2 with rfl | hs3
        · exact Set.mem_insert ws1 _
        · exact False.elim (List.not_mem_nil hs3)
  have hprod : [ws1, ws2, ws1].prod = ws1 * ws2 * ws1 := by
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  exact weylLength_eq ⟨[ws1, ws2, ws1], hlist, hprod, rfl⟩ w3_short_ne_w0

private lemma w3_lengths :
    weylLength h3 Δ3 1 = 0 ∧ weylLength h3 Δ3 ws1 = 1 ∧ weylLength h3 Δ3 ws2 = 1 ∧
    weylLength h3 Δ3 (ws1 * ws2) = 2 ∧ weylLength h3 Δ3 (ws2 * ws1) = 2 ∧
    weylLength h3 Δ3 (ws1 * ws2 * ws1) = 3 :=
  ⟨w3_len_one, w3_len_ws1, w3_len_ws2, w3_len_ws12, w3_len_ws21, w3_len_w0⟩

private def I3 : Set h3.root := {mkRoot 0}

private lemma I3_subset : I3 ⊆ (Δ3.support : Set h3.root) := by
  rintro _ rfl; simp [Δ3]

private lemma mem_parabolicWeyl_I3 (u : W3) :
    u ∈ parabolicWeyl h3 I3 ↔ u = 1 ∨ u = ws1 := by
  let H : Subgroup W3 :=
    { carrier := {1, ws1}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [ws1_sq]
      one_mem' := by simp
      inv_mem' := by
        rintro a (rfl | rfl)
        · simp
        · simp [inv_eq_of_mul_eq_one_right ws1_sq] }
  have heq : parabolicWeyl h3 I3 = H := le_antisymm
    ((Subgroup.closure_le H).mpr (by
      rintro _ ⟨_, rfl, rfl⟩; exact Set.mem_insert_of_mem 1 rfl))
    (fun v hv => by
      rcases (show v = 1 ∨ v = ws1 from hv) with rfl | rfl
      · exact one_mem _
      · exact Subgroup.subset_closure ⟨mkRoot 0, rfl, rfl⟩)
  rw [heq]; rfl

private lemma ws1_longest : IsLongestElement h3 Δ3 I3 ws1 :=
  ⟨(mem_parabolicWeyl_I3 ws1).mpr (Or.inr rfl), fun u hu => by
    rcases (mem_parabolicWeyl_I3 u).mp hu with rfl | rfl <;> simp [w3_lengths]⟩

private lemma one_mem_minCoset : (1 : W3) ∈ minCosetReps h3 Δ3 I3 := fun u hu => by
  rcases (mem_parabolicWeyl_I3 u).mp hu with rfl | rfl <;> simp [w3_lengths]

private lemma ws21_mem_minCoset : ws2 * ws1 ∈ minCosetReps h3 Δ3 I3 := fun u hu => by
  rcases (mem_parabolicWeyl_I3 u).mp hu with rfl | rfl
  · simp
  · rw [← mul_assoc, w3_lengths.2.2.2.2.1, w3_lengths.2.2.2.2.2]; omega

private lemma bruhat_ws1_w0 : BruhatLE h3 Δ3 (ws1 * 1) (ws1 * (ws2 * ws1)) := by
  rw [mul_one, ← mul_assoc]
  exact Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single ⟨ws2, ⟨mkRoot 1, rfl⟩, rfl, by simp [w3_lengths]⟩)
    ⟨ws1, ⟨mkRoot 0, rfl⟩, rfl, by simp [w3_lengths]⟩

private def lam3 : Module.Dual ℂ h3 := -α1 - (2 : ℂ) • α2

private lemma dot_ws1_eq : dotAction h3 Δ3 (ws1 * 1) μ3 = lam3 := by
  rw [mul_one, dotAction, rho3_eq]
  have hsh : μ3 + (α1 + α2) = -(α1 + α2) := by dsimp [μ3]; ext x; simp; ring
  rw [hsh, smul_neg, smul_add, ws_actions.1, ws_actions.2.1]
  dsimp [lam3]; ext x; simp; ring

private lemma dot_w0_eq : dotAction h3 Δ3 (ws1 * (ws2 * ws1)) μ3 = 0 := by
  rw [dotAction, rho3_eq]
  have hsh : μ3 + (α1 + α2) = -(α1 + α2) := by dsimp [μ3]; ext x; simp; ring
  rw [hsh, smul_neg, mul_smul, mul_smul]
  simp only [smul_add, smul_neg, ws_actions]
  ext x; simp; try ring

private lemma inLeviRoots_I3_iff (k : Fin 6) :
    InLeviRoots h3 I3 (mkRoot k) ↔ k = 0 ∨ k = 3 := by
  have hsp : Submodule.span ℤ ((fun β : h3.root => (β : Module.Dual ℂ h3)) '' I3) =
      Submodule.span ℤ {α1} := by simp [I3, mkRoot_coe, rootFun]
  dsimp only [InLeviRoots]
  rw [mkRoot_coe, hsp, Submodule.mem_span_singleton]
  obtain ⟨ha1, ha2, _, _⟩ := α12_cH
  constructor
  · rintro ⟨n, hn⟩
    have h1' : (n : ℂ) * 2 = rootFun k cH1 := by
      have : n • (α1 cH1) = rootFun k cH1 := congr_arg (fun f : Module.Dual ℂ h3 => f cH1) hn
      rwa [ha1, zsmul_eq_mul] at this
    have h2' : (n : ℂ) * (-1) = rootFun k cH2 := by
      have : n • (α1 cH2) = rootFun k cH2 := congr_arg (fun f : Module.Dual ℂ h3 => f cH2) hn
      rwa [ha2, zsmul_eq_mul] at this
    have hrel : rootFun k cH1 + 2 * rootFun k cH2 = 0 := by linear_combination -h1' - 2 * h2'
    have hev1 : rootFun k cH1 = (rootFun k cH1, rootFun k cH2).1 := rfl
    have hev2 : rootFun k cH2 = (rootFun k cH1, rootFun k cH2).2 := rfl
    rw [hev1, hev2, rootFun_eval k] at hrel
    fin_cases k <;> (simp only at hrel ⊢; try norm_num at hrel; try simp)
  · rintro (rfl | rfl)
    · exact ⟨1, one_zsmul α1⟩
    · exact ⟨-1, neg_one_zsmul α1⟩

private lemma mem_parabolic_I3_iff (X : g3) :
    X ∈ parabolicSubspace h3 Δ3 I3 ↔ X.1 2 1 = 0 ∧ X.1 2 0 = 0 := by
  have hroot : ∀ k : Fin 6, rootSubspace h3 (mkRoot k) = Submodule.span ℂ {rootVec k} :=
    rootSpace_eq_span
  constructor
  · intro hX
    let P0 : Submodule ℂ g3 :=
      { carrier := {Y : g3 | Y.1 2 1 = 0 ∧ Y.1 2 0 = 0}
        add_mem' := fun {Y Z} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun _ {Y} ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
    have hle : parabolicSubspace h3 Δ3 I3 ≤ P0 := sup_le
      (fun Y hY => ⟨hY fin3_ne.2.2.2.2.2, hY fin3_ne.2.2.2.2.1⟩)
      (iSup_le fun r => iSup_le fun hr => by
        obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
        rw [Δ3_isPos_iff, inLeviRoots_I3_iff] at hr
        rw [hroot k, Submodule.span_singleton_le_iff_mem]
        rcases hr with (rfl | rfl | rfl) | (rfl | rfl) <;>
          simp [P0, rootVec, bE1, bE2, bE12, bF1, eMat])
    exact hle hX
  · rintro ⟨h21, h20⟩
    have hdiag : X.1 0 0 • bH1 + (-X.1 2 2) • bH2 ∈ parabolicSubspace h3 Δ3 I3 :=
      Submodule.mem_sup_left (add_mem (h3.toSubmodule.smul_mem _ cH1.2)
        (h3.toSubmodule.smul_mem _ cH2.2))
    have hrv : ∀ k : Fin 6, (Δ3.IsPos (mkRoot k) ∨ InLeviRoots h3 I3 (mkRoot k)) →
        rootVec k ∈ parabolicSubspace h3 Δ3 I3 := fun k hk =>
      Submodule.mem_sup_right <|
        (le_iSup₂ (f := fun (α : h3.root) (_ : Δ3.IsPos α ∨ InLeviRoots h3 I3 α) =>
          rootSubspace h3 α) (mkRoot k) hk)
          (by rw [hroot k]; exact Submodule.subset_span rfl)
    rw [sl3_decomp X, h21, h20, zero_smul, zero_smul, add_zero, add_zero]
    exact add_mem (add_mem (add_mem (add_mem hdiag
      (Submodule.smul_mem _ _ (hrv 0 (Or.inl ((Δ3_isPos_iff 0).mpr (Or.inl rfl))))))
      (Submodule.smul_mem _ _ (hrv 1 (Or.inl ((Δ3_isPos_iff 1).mpr (Or.inr (Or.inl rfl)))))))
      (Submodule.smul_mem _ _ (hrv 2 (Or.inl ((Δ3_isPos_iff 2).mpr (Or.inr (Or.inr rfl)))))))
      (Submodule.smul_mem _ _ (hrv 3 (Or.inr ((inLeviRoots_I3_iff 3).mpr (Or.inr rfl)))))

private lemma nilradical_I3_le (X : g3) (hX : X ∈ nilradicalSubspace h3 Δ3 I3) :
    X.1 2 2 = 0 := by
  let N0 : Submodule ℂ g3 :=
    { carrier := {Y : g3 | Y.1 2 2 = 0}
      add_mem' := fun {Y Z} (ha : Y.1 2 2 = 0) (hb : Z.1 2 2 = 0) => by
        change (Y.1 + Z.1) 2 2 = 0; simp [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun c {Y} (ha : Y.1 2 2 = 0) => by
        change (c • Y.1) 2 2 = 0; simp [ha] }
  have hle : nilradicalSubspace h3 Δ3 I3 ≤ N0 := iSup_le fun r => iSup_le fun hr => by
    obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
    rw [Δ3_isPos_iff, inLeviRoots_I3_iff] at hr
    have hk : rootSubspace h3 (mkRoot k) = Submodule.span ℂ {rootVec k} := rootSpace_eq_span k
    change rootSubspace h3 (mkRoot k) ≤ N0
    rw [hk, Submodule.span_singleton_le_iff_mem]
    rcases hr.1 with rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hr.2
    · change (rootVec 1).1 2 2 = 0; simp [rootVec, bE2, eMat]
    · change (rootVec 2).1 2 2 = 0; simp [rootVec, bE12, eMat]
  exact hle hX

/-! ### Section 4: Explicit Parabolic Verma `M_I(lam3) = L(lam3)` and Trivial `L(0)` -/

private abbrev VMod : Type := (ℕ × ℕ) →₀ ℂ
private abbrev eV (a b : ℕ) : VMod := Finsupp.single (a, b) 1

private def genOp (k : Fin 8) : VMod →ₗ[ℂ] VMod :=
  Finsupp.lsum ℂ fun p : ℕ × ℕ => LinearMap.toSpanSingleton ℂ VMod <|
    let a := p.1; let b := p.2
    match k with
    | 0 => ((a : ℂ) - (b : ℂ)) • eV a b
    | 1 => ((-3 : ℂ) - 2 * (a : ℂ) - (b : ℂ)) • eV a b
    | 2 => if b = 0 then 0 else (-(b : ℂ)) • eV (a + 1) (b - 1)
    | 3 => if a = 0 then 0 else (-(a : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • eV (a - 1) b
    | 4 => if b = 0 then 0 else (-(b : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • eV a (b - 1)
    | 5 => if a = 0 then 0 else (-(a : ℂ)) • eV (a - 1) (b + 1)
    | 6 => eV (a + 1) b
    | 7 => eV a (b + 1)

private lemma genOp_eV (k : Fin 8) (a b : ℕ) :
    genOp k (eV a b) =
      match k with
      | 0 => ((a : ℂ) - (b : ℂ)) • eV a b
      | 1 => ((-3 : ℂ) - 2 * (a : ℂ) - (b : ℂ)) • eV a b
      | 2 => if b = 0 then 0 else (-(b : ℂ)) • eV (a + 1) (b - 1)
      | 3 => if a = 0 then 0 else (-(a : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • eV (a - 1) b
      | 4 => if b = 0 then 0 else (-(b : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • eV a (b - 1)
      | 5 => if a = 0 then 0 else (-(a : ℂ)) • eV (a - 1) (b + 1)
      | 6 => eV (a + 1) b
      | 7 => eV a (b + 1) := by
  simp [genOp, eV]

private def sl3Lin : g3 →ₗ[ℂ] Module.End ℂ VMod :=
  sl3Basis.constr ℂ genOp

private lemma sl3Lin_basis (k : Fin 8) : sl3Lin (sl3Vec k) = genOp k := by
  have hk : sl3Vec k = sl3Basis k := by simp [sl3Basis]
  rw [hk]; exact sl3Basis.constr_basis ℂ genOp k

private lemma sl3Lin_eq_sum (X : g3) : sl3Lin X = ∑ k : Fin 8, sl3Coord X k • genOp k := by
  conv_lhs => rw [← sl3Basis.sum_repr X, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, sl3Basis_repr]
  exact congr_arg (sl3Coord X k • ·) (sl3Basis.constr_basis ℂ genOp k)

private lemma sl3Vec_pair_br {i j : Fin 8} (hij : i < j) :
    (i = 0 ∧ j = 1 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 0 ∧ j = 2 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (2 : ℂ) • sl3Vec 2) ∨
    (i = 0 ∧ j = 3 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 3) ∨
    (i = 0 ∧ j = 4 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (1 : ℂ) • sl3Vec 4) ∨
    (i = 0 ∧ j = 5 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-2 : ℂ) • sl3Vec 5) ∨
    (i = 0 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (1 : ℂ) • sl3Vec 6) ∨
    (i = 0 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 7) ∨
    (i = 1 ∧ j = 2 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 2) ∨
    (i = 1 ∧ j = 3 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (2 : ℂ) • sl3Vec 3) ∨
    (i = 1 ∧ j = 4 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (1 : ℂ) • sl3Vec 4) ∨
    (i = 1 ∧ j = 5 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (1 : ℂ) • sl3Vec 5) ∨
    (i = 1 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-2 : ℂ) • sl3Vec 6) ∨
    (i = 1 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 7) ∨
    (i = 2 ∧ j = 3 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 4) ∨
    (i = 2 ∧ j = 4 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 2 ∧ j = 5 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 0) ∨
    (i = 2 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 2 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 6) ∨
    (i = 3 ∧ j = 4 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 3 ∧ j = 5 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 3 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 1) ∨
    (i = 3 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 5) ∨
    (i = 4 ∧ j = 5 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 3) ∨
    (i = 4 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 2) ∨
    (i = 4 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = sl3Vec 0 + sl3Vec 1) ∨
    (i = 5 ∧ j = 6 ∧ ⁅sl3Vec i, sl3Vec j⁆ = (-1 : ℂ) • sl3Vec 7) ∨
    (i = 5 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) ∨
    (i = 6 ∧ j = 7 ∧ ⁅sl3Vec i, sl3Vec j⁆ = 0) := by
  have br : ∀ (p q : Fin 8) (Z : g3),
      (sl3Vec p).1 * (sl3Vec q).1 - (sl3Vec q).1 * (sl3Vec p).1 = Z.1 →
      ⁅sl3Vec p, sl3Vec q⁆ = Z := fun _ _ _ h => Subtype.ext h
  have s01 : ⁅sl3Vec 0, sl3Vec 1⁆ = 0 := br 0 1 _ (by simp [sl3Vec, bH1, bH2, eMat, sub_mul, mul_sub])
  have s02 : ⁅sl3Vec 0, sl3Vec 2⁆ = (2 : ℂ) • sl3Vec 2 :=
    br 0 2 _ (by simp [sl3Vec, bH1, bE1, eMat, sub_mul, mul_sub]; ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num)
  have s03 : ⁅sl3Vec 0, sl3Vec 3⁆ = (-1 : ℂ) • sl3Vec 3 :=
    br 0 3 _ (by simp [sl3Vec, bH1, bE2, eMat, sub_mul, mul_sub])
  have s04 : ⁅sl3Vec 0, sl3Vec 4⁆ = (1 : ℂ) • sl3Vec 4 :=
    br 0 4 _ (by simp [sl3Vec, bH1, bE12, eMat, sub_mul, mul_sub])
  have s05 : ⁅sl3Vec 0, sl3Vec 5⁆ = (-2 : ℂ) • sl3Vec 5 :=
    br 0 5 _ (by simp [sl3Vec, bH1, bF1, eMat, sub_mul, mul_sub]; ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num)
  have s06 : ⁅sl3Vec 0, sl3Vec 6⁆ = (1 : ℂ) • sl3Vec 6 :=
    br 0 6 _ (by simp [sl3Vec, bH1, bF2, eMat, sub_mul, mul_sub])
  have s07 : ⁅sl3Vec 0, sl3Vec 7⁆ = (-1 : ℂ) • sl3Vec 7 :=
    br 0 7 _ (by simp [sl3Vec, bH1, bF12, eMat, sub_mul, mul_sub])
  have s12 : ⁅sl3Vec 1, sl3Vec 2⁆ = (-1 : ℂ) • sl3Vec 2 :=
    br 1 2 _ (by simp [sl3Vec, bH2, bE1, eMat, sub_mul, mul_sub])
  have s13 : ⁅sl3Vec 1, sl3Vec 3⁆ = (2 : ℂ) • sl3Vec 3 :=
    br 1 3 _ (by simp [sl3Vec, bH2, bE2, eMat, sub_mul, mul_sub]; ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num)
  have s14 : ⁅sl3Vec 1, sl3Vec 4⁆ = (1 : ℂ) • sl3Vec 4 :=
    br 1 4 _ (by simp [sl3Vec, bH2, bE12, eMat, sub_mul, mul_sub])
  have s15 : ⁅sl3Vec 1, sl3Vec 5⁆ = (1 : ℂ) • sl3Vec 5 :=
    br 1 5 _ (by simp [sl3Vec, bH2, bF1, eMat, sub_mul, mul_sub])
  have s16 : ⁅sl3Vec 1, sl3Vec 6⁆ = (-2 : ℂ) • sl3Vec 6 :=
    br 1 6 _ (by simp [sl3Vec, bH2, bF2, eMat, sub_mul, mul_sub]; ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num)
  have s17 : ⁅sl3Vec 1, sl3Vec 7⁆ = (-1 : ℂ) • sl3Vec 7 :=
    br 1 7 _ (by simp [sl3Vec, bH2, bF12, eMat, sub_mul, mul_sub])
  have s23 : ⁅sl3Vec 2, sl3Vec 3⁆ = sl3Vec 4 := br 2 3 _ (by simp [sl3Vec, bE1, bE2, bE12, eMat])
  have s24 : ⁅sl3Vec 2, sl3Vec 4⁆ = 0 := br 2 4 _ (by simp [sl3Vec, bE1, bE12, eMat])
  have s25 : ⁅sl3Vec 2, sl3Vec 5⁆ = sl3Vec 0 := br 2 5 _ (by simp [sl3Vec, bE1, bF1, bH1, eMat])
  have s26 : ⁅sl3Vec 2, sl3Vec 6⁆ = 0 := br 2 6 _ (by simp [sl3Vec, bE1, bF2, eMat])
  have s27 : ⁅sl3Vec 2, sl3Vec 7⁆ = (-1 : ℂ) • sl3Vec 6 := br 2 7 _ (by simp [sl3Vec, bE1, bF12, bF2, eMat])
  have s34 : ⁅sl3Vec 3, sl3Vec 4⁆ = 0 := br 3 4 _ (by simp [sl3Vec, bE2, bE12, eMat])
  have s35 : ⁅sl3Vec 3, sl3Vec 5⁆ = 0 := br 3 5 _ (by simp [sl3Vec, bE2, bF1, eMat])
  have s36 : ⁅sl3Vec 3, sl3Vec 6⁆ = sl3Vec 1 := br 3 6 _ (by simp [sl3Vec, bE2, bF2, bH2, eMat])
  have s37 : ⁅sl3Vec 3, sl3Vec 7⁆ = sl3Vec 5 := br 3 7 _ (by simp [sl3Vec, bE2, bF12, bF1, eMat])
  have s45 : ⁅sl3Vec 4, sl3Vec 5⁆ = (-1 : ℂ) • sl3Vec 3 := br 4 5 _ (by simp [sl3Vec, bE12, bF1, bE2, eMat])
  have s46 : ⁅sl3Vec 4, sl3Vec 6⁆ = sl3Vec 2 := br 4 6 _ (by simp [sl3Vec, bE12, bF2, bE1, eMat])
  have s47 : ⁅sl3Vec 4, sl3Vec 7⁆ = sl3Vec 0 + sl3Vec 1 :=
    br 4 7 _ (by ext r s; fin_cases r <;> fin_cases s <;> simp [sl3Vec, bE12, bF12, bH1, bH2, eMat])
  have s56 : ⁅sl3Vec 5, sl3Vec 6⁆ = (-1 : ℂ) • sl3Vec 7 := br 5 6 _ (by simp [sl3Vec, bF1, bF2, bF12, eMat])
  have s57 : ⁅sl3Vec 5, sl3Vec 7⁆ = 0 := br 5 7 _ (by simp [sl3Vec, bF1, bF12, eMat])
  have s67 : ⁅sl3Vec 6, sl3Vec 7⁆ = 0 := br 6 7 _ (by simp [sl3Vec, bF2, bF12, eMat])
  have hij' : (i : ℕ) < (j : ℕ) := hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij' ⊢ <;> (try omega)
  · exact Or.inl ⟨rfl, rfl, s01⟩
  · exact Or.inr <| Or.inl ⟨rfl, rfl, s02⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s03⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s04⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s05⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s06⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s07⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s12⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s13⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s14⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s15⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s16⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s17⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s23⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s24⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s25⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s26⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s27⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s34⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s35⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s36⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s37⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s45⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s46⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s47⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s56⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, s57⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, s67⟩

private lemma genOp_comm_apply (i j : Fin 8) (a b : ℕ) :
    sl3Lin ⁅sl3Vec i, sl3Vec j⁆ (eV a b) =
      genOp i (genOp j (eV a b)) - genOp j (genOp i (eV a b)) := by
  have sm_eV : ∀ (p q : ℕ) (c d : ℂ), c = d → c • eV p q = d • eV p q :=
    fun _ _ _ _ h => congr_arg (· • eV _ _) h
  have zsub_eV : ∀ (p q : ℕ) (c d : ℂ), c = d → (0 : VMod) = c • eV p q - d • eV p q :=
    fun _ _ _ _ h => by rw [h, sub_self]
  wlog hij : i < j generalizing i j
  · rcases lt_or_eq_of_le (not_lt.mp hij) with hlt | rfl
    · rw [← lie_skew, map_neg, LinearMap.neg_apply, this j i hlt, neg_sub]
    · rw [lie_self, map_zero, LinearMap.zero_apply, sub_self]
  rcases sl3Vec_pair_br hij with
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  all_goals
    rw [h]
    simp only [map_zero, map_add, map_smul, sl3Lin_basis, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.smul_apply]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [genOp_eV, map_zero, map_smul, if_true, Nat.succ_ne_zero, if_false,
        Nat.add_sub_cancel, smul_zero, zero_smul, zero_add, sub_zero, zero_sub, sub_self,
        smul_smul] <;>
      try (rw [← sub_smul]; exact sm_eV _ _ _ _ (by push_cast; ring))
    all_goals
      try (split_ifs <;> simp only [smul_zero, sub_self, smul_smul])
    all_goals
      try (exact zsub_eV _ _ _ _ (by push_cast; ring))
    all_goals
      try (rw [← neg_smul]; exact sm_eV _ _ _ _ (by push_cast; ring))
    all_goals
      try (rw [← add_smul, ← sub_smul]; exact sm_eV _ _ _ _ (by push_cast; ring))
    all_goals
      try (rw [← add_smul]; exact sm_eV _ _ _ _ (by push_cast; ring))
    all_goals
      try (exact sm_eV _ _ _ _ (by push_cast; ring))

private lemma genOp_bracket (i j : Fin 8) :
    sl3Lin ⁅sl3Vec i, sl3Vec j⁆ = genOp i ∘ₗ genOp j - genOp j ∘ₗ genOp i :=
  Finsupp.lhom_ext' fun ⟨a, b⟩ => LinearMap.ext_ring (genOp_comm_apply i j a b)

private lemma sl3Lin_map_lie (X Y : g3) :
    sl3Lin ⁅X, Y⁆ = sl3Lin X ∘ₗ sl3Lin Y - sl3Lin Y ∘ₗ sl3Lin X := by
  have hbil : ∀ A B : g3, sl3Lin ⁅A, B⁆ =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (sl3Coord A i * sl3Coord B j) • sl3Lin ⁅sl3Vec i, sl3Vec j⁆ := fun A B => by
    have hA : A = ∑ i : Fin 8, sl3Coord A i • sl3Vec i := by
      simp only [Fin.sum_univ_eight, sl3Coord, sl3Vec]; exact sl3_decomp A
    have hB : B = ∑ j : Fin 8, sl3Coord B j • sl3Vec j := by
      simp only [Fin.sum_univ_eight, sl3Coord, sl3Vec]; exact sl3_decomp B
    conv_lhs => rw [hA, hB]
    rw [sum_lie, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_lie, lie_sum, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, map_smul, smul_smul]
  have hcomp : ∀ A B : g3, sl3Lin A ∘ₗ sl3Lin B =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (sl3Coord A i * sl3Coord B j) • (genOp i ∘ₗ genOp j) := fun A B => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, sl3Lin_eq_sum B, sl3Lin_eq_sum A, LinearMap.sum_apply,
      map_sum, LinearMap.smul_apply, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hswap : (∑ j : Fin 8, ∑ i : Fin 8,
      (sl3Coord Y j * sl3Coord X i) • (genOp j ∘ₗ genOp i)) =
      ∑ i : Fin 8, ∑ j : Fin 8,
      (sl3Coord Y j * sl3Coord X i) • (genOp j ∘ₗ genOp i) := Finset.sum_comm
  rw [hbil X Y, hcomp X Y, hcomp Y X,
    show (∑ i : Fin 8, ∑ j : Fin 8, (sl3Coord Y i * sl3Coord X j) • (genOp i ∘ₗ genOp j)) =
      ∑ i : Fin 8, ∑ j : Fin 8, (sl3Coord Y j * sl3Coord X i) • (genOp j ∘ₗ genOp i) from hswap]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [genOp_bracket, mul_comm (sl3Coord Y j)]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_sub]

private def sl3Rep :
    letI := LieRing.ofAssociativeRing (A := Module.End ℂ VMod)
    g3 →ₗ⁅ℂ⁆ Module.End ℂ VMod :=
  letI := LieRing.ofAssociativeRing (A := Module.End ℂ VMod)
  { sl3Lin with map_lie' := fun {X Y} => sl3Lin_map_lie X Y }

private abbrev U3 : Type := UniversalEnvelopingAlgebra ℂ g3
private abbrev ιU (X : g3) : U3 := UniversalEnvelopingAlgebra.ι ℂ X

private def u3AlgHom : U3 →ₐ[ℂ] Module.End ℂ VMod :=
  letI := LieRing.ofAssociativeRing (A := Module.End ℂ VMod)
  UniversalEnvelopingAlgebra.lift ℂ sl3Rep

private structure MXCarrier where
  val : VMod

private instance : AddCommGroup MXCarrier where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congr_arg MXCarrier.mk (add_assoc _ _ _)
  zero_add _ := congr_arg MXCarrier.mk (zero_add _)
  add_zero _ := congr_arg MXCarrier.mk (add_zero _)
  add_comm _ _ := congr_arg MXCarrier.mk (add_comm _ _)
  neg_add_cancel _ := congr_arg MXCarrier.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congr_arg MXCarrier.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg MXCarrier.mk (zero_nsmul _)
  nsmul_succ n _ := congr_arg MXCarrier.mk (succ_nsmul _ n)
  zsmul_zero' _ := congr_arg MXCarrier.mk (zero_zsmul _)
  zsmul_succ' n _ := congr_arg MXCarrier.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congr_arg MXCarrier.mk (SubNegMonoid.zsmul_neg' n _)

private instance : Module U3 MXCarrier where
  smul u a := ⟨u3AlgHom u a.val⟩
  one_smul a := congr_arg MXCarrier.mk (by rw [map_one]; rfl)
  mul_smul u v a := congr_arg MXCarrier.mk (by rw [map_mul]; rfl)
  smul_zero u := congr_arg MXCarrier.mk (map_zero _)
  smul_add u a b := congr_arg MXCarrier.mk (map_add _ _ _)
  add_smul u v a := congr_arg MXCarrier.mk (by rw [map_add]; rfl)
  zero_smul a := congr_arg MXCarrier.mk (by rw [map_zero]; rfl)

private def MXObj : ModuleCat.{0} U3 := ModuleCat.of U3 MXCarrier

private def toMX : VMod →+ MXObj where
  toFun v := (⟨v⟩ : MXCarrier)
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev eM (a b : ℕ) : MXObj := toMX (eV a b)

private lemma mx_ext {x y : MXObj} (h : MXCarrier.val x = MXCarrier.val y) : x = y := by
  cases x; cases y; exact congr_arg MXCarrier.mk h

private lemma mx_smul_iota (X : g3) (v : MXObj) :
    (ιU X) • v = toMX (sl3Lin X v.val) := by
  let _ := LieRing.ofAssociativeRing (A := Module.End ℂ VMod)
  apply mx_ext
  change u3AlgHom (ιU X) v.val = sl3Lin X v.val
  rw [u3AlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

private lemma mx_smul_alg (c : ℂ) (v : MXObj) :
    (algebraMap ℂ U3 c) • v = toMX (c • v.val) := by
  apply mx_ext
  change u3AlgHom (algebraMap ℂ U3 c) v.val = c • v.val
  rw [AlgHom.commutes]; rfl

private lemma mx_smul_c (c : ℂ) (v : MXObj) : c • v = toMX (c • v.val) :=
  mx_smul_alg c v

private lemma toMX_smul (c : ℂ) (v : VMod) :
    toMX (c • v) = (algebraMap ℂ U3 c) • toMX v :=
  (mx_smul_alg c (toMX v)).symm

@[simp] private lemma toMX_val (v : VMod) : MXCarrier.val (toMX v) = v := rfl

private lemma mx_sum_eM (v : MXObj) :
    v = ∑ p ∈ (MXCarrier.val v).support, (algebraMap ℂ U3 (MXCarrier.val v p)) • eM p.1 p.2 := by
  set vv : VMod := MXCarrier.val v
  have hv : vv = ∑ p ∈ vv.support, vv p • eV p.1 p.2 := by
    conv_lhs => rw [← Finsupp.sum_single vv]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ => by simp [eV]
  have h1 : v = toMX (∑ p ∈ vv.support, vv p • eV p.1 p.2) := congr_arg toMX hv
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun p _ => toMX_smul _ _

private lemma mx_pow_F2_F12 (a b : ℕ) :
    ((ιU bF2 ^ a) * (ιU bF12 ^ b)) • eM 0 0 = eM a b := by
  have h2 : ∀ k : ℕ, (ιU bF12 ^ k) • eM 0 0 = eM 0 k := by
    intro k; induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih =>
        rw [pow_succ', mul_smul, ih, mx_smul_iota]
        exact congr_arg toMX ((congr_arg (fun f : Module.End ℂ VMod => f (eV 0 k))
          (sl3Lin_basis 7)).trans (genOp_eV 7 0 k))
  rw [mul_smul, h2 b]
  induction a with
  | zero => rw [pow_zero, one_smul]
  | succ a ih =>
      rw [pow_succ', mul_smul, ih, mx_smul_iota]
      exact congr_arg toMX ((congr_arg (fun f : Module.End ℂ VMod => f (eV a b))
        (sl3Lin_basis 6)).trans (genOp_eV 6 a b))

private lemma mx_h3_weight (a b : ℕ) (x : h3) :
    (ιU x.1) • eM a b =
      (lam3 - (a : ℂ) • α2 - (b : ℂ) • α12) x • eM a b := by
  have htr : x.1.1 0 0 + x.1.1 1 1 + x.1.1 2 2 = 0 := (mem_sl3_iff x.1.1).mp x.1.2
  have hx : x.1 = x.1.1 0 0 • bH1 + (-x.1.1 2 2) • bH2 := by
    have hd := x.2
    conv_lhs => rw [sl3_decomp x.1]
    rw [hd fin3_ne.1, hd fin3_ne.2.2.2.1, hd fin3_ne.2.1,
      hd fin3_ne.2.2.1, hd fin3_ne.2.2.2.2.2, hd fin3_ne.2.2.2.2.1]
    simp only [zero_smul, add_zero]
  rw [mx_smul_iota, hx, map_add, map_smul, map_smul, mx_smul_c]
  apply congr_arg toMX
  change (x.1.1 0 0 • sl3Lin (sl3Vec 0) + (-x.1.1 2 2) • sl3Lin (sl3Vec 1)) (eV a b) = _
  rw [sl3Lin_basis 0, sl3Lin_basis 1]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, genOp_eV, smul_smul,
    ← add_smul, lam3, α1, α2, α12, diagCoord_apply, LinearMap.sub_apply, smul_eq_mul]
  congr 1
  linear_combination (1 + (a : ℂ)) * htr

private lemma mx_in_catO : isInParabolicCatO h3 Δ3 I3 MXObj := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨{eM 0 0}, eq_top_iff.mpr fun v _ => ?_⟩⟩
    rw [mx_sum_eM v]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← mx_pow_F2_F12 p.1 p.2, ← mul_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
  · rw [eq_top_iff]; intro v _
    rw [mx_sum_eM v]
    refine Submodule.sum_mem _ fun p _ => ?_
    change (v.val p) • eM p.1 p.2 ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mx_h3_weight p.1 p.2⟩)
  · intro v
    let D : ℕ := v.val.support.sup fun p => p.1 + p.2
    let S : Finset (ℕ × ℕ) :=
      (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter fun p => p.1 + p.2 ≤ D
    let W : Submodule ℂ MXObj := Submodule.span ℂ ((fun p : ℕ × ℕ => eM p.1 p.2) '' S)
    have hWfd : FiniteDimensional ℂ W :=
      Module.Finite.span_of_finite ℂ (S.finite_toSet.image _)
    have heV_mem : ∀ a b : ℕ, a + b ≤ D → eM a b ∈ W := fun a b hab =>
      Submodule.subset_span ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, hab⟩, rfl⟩
    have hvW : v ∈ W := by
      rw [mx_sum_eM v]
      exact Submodule.sum_mem W fun p hp =>
        W.smul_mem (v.val p)
          (heV_mem p.1 p.2 (Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp))
    refine ⟨W, hWfd, hvW, fun X hX w hw => ?_⟩
    obtain ⟨h21, h20⟩ := (mem_parabolic_I3_iff X).mp hX
    have hgen_W : ∀ k : Fin 8, k ≠ 6 → k ≠ 7 → ∀ a b : ℕ, a + b ≤ D →
        toMX (genOp k (eV a b)) ∈ W := by
      intro k hk6 hk7 a b hab
      have hsm : ∀ (c : ℂ) (x y : ℕ), x + y ≤ D → toMX (c • eV x y) ∈ W := fun c x y hxy => by
        rw [toMX_smul]; exact W.smul_mem c (heV_mem x y hxy)
      fin_cases k <;> dsimp only
      · rw [genOp_eV]; exact hsm _ a b hab
      · rw [genOp_eV]; exact hsm _ a b hab
      · rw [genOp_eV]
        by_cases hb : b = 0
        · rw [if_pos hb, map_zero]; exact zero_mem W
        · rw [if_neg hb]; exact hsm _ _ _ (by omega)
      · rw [genOp_eV]
        by_cases ha : a = 0
        · rw [if_pos ha, map_zero]; exact zero_mem W
        · rw [if_neg ha]; exact hsm _ _ _ (by omega)
      · have hg4 : genOp 4 (eV a b) =
            if b = 0 then 0 else (-(b : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • eV a (b - 1) := by
          rw [genOp_eV]
        change toMX (genOp 4 (eV a b)) ∈ W; rw [hg4]
        by_cases hb : b = 0
        · rw [if_pos hb, map_zero]; exact zero_mem W
        · rw [if_neg hb]; exact hsm _ _ _ (by omega)
      · have hg5 : genOp 5 (eV a b) =
            if a = 0 then 0 else (-(a : ℂ)) • eV (a - 1) (b + 1) := by
          rw [genOp_eV]
        change toMX (genOp 5 (eV a b)) ∈ W; rw [hg5]
        by_cases ha : a = 0
        · rw [if_pos ha, map_zero]; exact zero_mem W
        · rw [if_neg ha]; exact hsm _ _ _ (by omega)
      · exact absurd rfl hk6
      · exact absurd rfl hk7
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [smul_add]; exact add_mem hx hy)
      (fun c x _ hx => by
        change (ιU X) • (algebraMap ℂ U3 c • x) ∈ W
        rw [smul_smul, ← Algebra.commutes, ← smul_smul]; exact W.smul_mem c hx) hw
    rintro _ ⟨⟨a, b⟩, hpS, rfl⟩
    have hab : a + b ≤ D := (Finset.mem_filter.mp hpS).2
    change (ιU X) • eM a b ∈ W
    rw [mx_smul_iota, sl3Lin_eq_sum X, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem W fun k _ => ?_
    rw [LinearMap.smul_apply, toMX_smul]
    by_cases hk6 : k = 6
    · subst hk6; simp [sl3Coord, h21]
    · by_cases hk7 : k = 7
      · subst hk7; simp [sl3Coord, h20]
      · exact W.smul_mem (sl3Coord X k) (hgen_W k hk6 hk7 a b hab)

private def MX : ParabolicCatO h3 Δ3 I3 := ⟨MXObj, mx_in_catO⟩

private def chiP (X : g3) : ℂ := 3 * X.1 2 2

private lemma u3_verma_lift (N : ModuleCat.{0} U3) (n0 : N)
    (hn0 : ∀ X ∈ parabolicSubspace h3 Δ3 I3, (ιU X) • n0 = algebraMap ℂ U3 (chiP X) • n0) :
    ∃ Φ : MXObj ⟶ N, Φ.hom (eM 0 0) = n0 := by
  have hpar : bH1 ∈ parabolicSubspace h3 Δ3 I3 ∧ bH2 ∈ parabolicSubspace h3 Δ3 I3 ∧
      bE1 ∈ parabolicSubspace h3 Δ3 I3 ∧ bE2 ∈ parabolicSubspace h3 Δ3 I3 ∧
      bE12 ∈ parabolicSubspace h3 Δ3 I3 ∧ bF1 ∈ parabolicSubspace h3 Δ3 I3 := by
    simp [mem_parabolic_I3_iff, bH1, bH2, bE1, bE2, bE12, bF1, eMat]
  have ubr : ∀ X Y : g3, ιU X * ιU Y = ιU Y * ιU X + ιU ⁅X, Y⁆ := fun X Y =>
    eq_add_of_sub_eq' (uea_ι_lie X Y).symm
  have ιU_zero : ιU 0 = 0 := map_zero (UniversalEnvelopingAlgebra.ι ℂ)
  have ιU_add : ∀ X Y : g3, ιU (X + Y) = ιU X + ιU Y := map_add (UniversalEnvelopingAlgebra.ι ℂ)
  have ιU_neg : ∀ X : g3, ιU (-X) = -ιU X := map_neg (UniversalEnvelopingAlgebra.ι ℂ)
  have ιU_smul : ∀ (c : ℂ) (X : g3), ιU (c • X) = c • ιU X :=
    map_smul (UniversalEnvelopingAlgebra.ι ℂ)
  have ucomm : ∀ {X Y : g3}, ⁅X, Y⁆ = 0 → ∀ k : ℕ, ιU X * ιU Y ^ k = ιU Y ^ k * ιU X := by
    intro X Y h0 k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← mul_assoc, ubr, h0, ιU_zero, add_zero, mul_assoc, ih, ← mul_assoc]
  have uad : ∀ {X Y : g3} (c : ℂ), ⁅X, Y⁆ = c • Y → ∀ k : ℕ,
      ιU X * ιU Y ^ k = ιU Y ^ k * ιU X + algebraMap ℂ U3 ((k : ℂ) * c) * ιU Y ^ k := by
    intro X Y c hc k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc (ιU Y ^ k), ubr, hc, ιU_smul,
          Algebra.smul_def, mul_add, ← mul_assoc (ιU Y ^ k) (algebraMap ℂ U3 c),
          ← Algebra.commutes c (ιU Y ^ k)]
        have h1 : algebraMap ℂ U3 (((k + 1 : ℕ) : ℂ) * c) =
            algebraMap ℂ U3 ((k : ℂ) * c) + algebraMap ℂ U3 c := by
          rw [← map_add]; congr 1; push_cast; ring
        rw [h1]; noncomm_ring
  have uder : ∀ {X Y Z : g3}, ⁅X, Y⁆ = Z → ⁅Y, Z⁆ = 0 → ∀ k : ℕ,
      ιU X * ιU Y ^ k = ιU Y ^ k * ιU X +
        (if k = 0 then 0 else algebraMap ℂ U3 (k : ℂ) * (ιU Y ^ (k - 1) * ιU Z)) := by
    intro X Y Z h1 h2 k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc (ιU Y ^ k), ubr, h1,
          if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ k' =>
            simp only [if_neg (Nat.succ_ne_zero k'), Nat.add_sub_cancel]
            have hZY : ιU Z * ιU Y = ιU Y * ιU Z := by
              have := ucomm h2 1; simpa [pow_one] using this.symm
            have hpow : ιU Y ^ k' * ιU Z * ιU Y = ιU Y ^ (k' + 1) * ιU Z := by
              rw [mul_assoc, hZY, ← mul_assoc, ← pow_succ]
            have hc : algebraMap ℂ U3 ((k' + 1 + 1 : ℕ) : ℂ) =
                algebraMap ℂ U3 ((k' + 1 : ℕ) : ℂ) + 1 := by
              rw [← map_one (algebraMap ℂ U3), ← map_add]; push_cast; rfl
            rw [mul_assoc (algebraMap ℂ U3 _), hpow, hc]; noncomm_ring
  have br_eq : ∀ X Y Z : g3, X.1 * Y.1 - Y.1 * X.1 = Z.1 → ⁅X, Y⁆ = Z := fun _ _ _ h => Subtype.ext h
  have b_F12_F2 : ⁅bF12, bF2⁆ = 0 := br_eq _ _ _ (by simp [bF12, bF2, eMat])
  have b_H1_F2 : ⁅bH1, bF2⁆ = (1 : ℂ) • bF2 :=
    br_eq _ _ _ (by simp [bH1, bF2, eMat, sub_mul, mul_sub])
  have b_H1_F12 : ⁅bH1, bF12⁆ = (-1 : ℂ) • bF12 :=
    br_eq _ _ _ (by simp [bH1, bF12, eMat, sub_mul, mul_sub])
  have b_H2_F2 : ⁅bH2, bF2⁆ = (-2 : ℂ) • bF2 :=
    br_eq _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;>
      (simp [bH2, bF2, eMat, sub_mul, mul_sub]; try norm_num))
  have b_H2_F12 : ⁅bH2, bF12⁆ = (-1 : ℂ) • bF12 :=
    br_eq _ _ _ (by simp [bH2, bF12, eMat, sub_mul, mul_sub])
  have b_E1_F2 : ⁅bE1, bF2⁆ = 0 := br_eq _ _ _ (by simp [bE1, bF2, eMat])
  have b_E1_F12 : ⁅bE1, bF12⁆ = -bF2 := br_eq _ _ _ (by simp [bE1, bF12, bF2, eMat])
  have b_F1_F2 : ⁅bF1, bF2⁆ = -bF12 := br_eq _ _ _ (by simp [bF1, bF2, bF12, eMat])
  have b_F1_F12 : ⁅bF1, bF12⁆ = 0 := br_eq _ _ _ (by simp [bF1, bF12, eMat])
  have b_E2_F2 : ⁅bE2, bF2⁆ = bH2 := br_eq _ _ _ (by simp [bE2, bF2, bH2, eMat])
  have b_E2_F12 : ⁅bE2, bF12⁆ = bF1 := br_eq _ _ _ (by simp [bE2, bF12, bF1, eMat])
  have b_E12_F2 : ⁅bE12, bF2⁆ = bE1 := br_eq _ _ _ (by simp [bE12, bF2, bE1, eMat])
  have b_E12_F12 : ⁅bE12, bF12⁆ = bH1 + bH2 :=
    br_eq _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [bE12, bF12, bH1, bH2, eMat])
  let wN (a b : ℕ) : N := (ιU bF2 ^ a * ιU bF12 ^ b) • n0
  let ΦC : VMod →ₗ[ℂ] N :=
    Finsupp.lsum ℂ fun p : ℕ × ℕ =>
      { toFun := fun c => algebraMap ℂ U3 c • wN p.1 p.2
        map_add' := fun c₁ c₂ => by rw [map_add, add_smul]
        map_smul' := fun c₁ c₂ => by
          change algebraMap ℂ U3 (c₁ * c₂) • wN p.1 p.2 =
            algebraMap ℂ U3 c₁ • (algebraMap ℂ U3 c₂ • wN p.1 p.2)
          rw [map_mul, mul_smul] }
  have hΦ_eV : ∀ a b : ℕ, ΦC (eV a b) = wN a b := fun a b => by
    simp only [ΦC, eV, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_smul]
  have hΦ_sm : ∀ (c : ℂ) (a b : ℕ), ΦC (c • eV a b) = algebraMap ℂ U3 c • wN a b :=
    fun c a b => by rw [LinearMap.map_smul, hΦ_eV]; rfl
  have hH1 : ∀ a b : ℕ, ιU bH1 • wN a b = algebraMap ℂ U3 ((a : ℂ) - (b : ℂ)) • wN a b := by
    intro a b; dsimp only [wN]
    have h0 : ιU bH1 • n0 = 0 := by rw [hn0 bH1 hpar.1]; simp [chiP, bH1, eMat]
    have hcb : ιU bF2 ^ a * (algebraMap ℂ U3 ((b : ℂ) * (-1)) * ιU bF12 ^ b) =
        algebraMap ℂ U3 ((b : ℂ) * (-1)) * (ιU bF2 ^ a * ιU bF12 ^ b) := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [← mul_smul, ← mul_assoc, uad 1 b_H1_F2 a, add_mul, mul_assoc (ιU bF2 ^ a),
      uad (-1) b_H1_F12 b, mul_add, add_smul, add_smul,
      ← mul_assoc (ιU bF2 ^ a) (ιU bF12 ^ b) (ιU bH1),
      mul_smul (ιU bF2 ^ a * ιU bF12 ^ b), h0, smul_zero, zero_add,
      hcb, mul_assoc (algebraMap ℂ U3 ((a : ℂ) * 1)),
      mul_smul (algebraMap ℂ U3 ((b : ℂ) * (-1))),
      mul_smul (algebraMap ℂ U3 ((a : ℂ) * 1)), ← add_smul, ← map_add]
    congr 2; ring
  have hH2 : ∀ a b : ℕ,
      ιU bH2 • wN a b = algebraMap ℂ U3 ((-3 : ℂ) - 2 * (a : ℂ) - (b : ℂ)) • wN a b := by
    intro a b; dsimp only [wN]
    have h0 : ιU bH2 • n0 = algebraMap ℂ U3 (-3) • n0 := by
      rw [hn0 bH2 hpar.2.1]; congr 2; simp [chiP, bH2, eMat]
    have hcomm3 : (ιU bF2 ^ a * ιU bF12 ^ b) * algebraMap ℂ U3 (-3) =
        algebraMap ℂ U3 (-3) * (ιU bF2 ^ a * ιU bF12 ^ b) :=
      (Algebra.commutes (-3) _).symm
    have hcommb : ιU bF2 ^ a * (algebraMap ℂ U3 ((b : ℂ) * (-1)) * ιU bF12 ^ b) =
        algebraMap ℂ U3 ((b : ℂ) * (-1)) * (ιU bF2 ^ a * ιU bF12 ^ b) := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [← mul_smul, ← mul_assoc, uad (-2) b_H2_F2 a, add_mul, mul_assoc (ιU bF2 ^ a),
      uad (-1) b_H2_F12 b, mul_add, add_smul, add_smul,
      ← mul_assoc (ιU bF2 ^ a) (ιU bF12 ^ b) (ιU bH2),
      mul_smul (ιU bF2 ^ a * ιU bF12 ^ b),
      h0, ← mul_smul, hcomm3, hcommb, mul_assoc (algebraMap ℂ U3 ((a : ℂ) * (-2))),
      mul_smul (algebraMap ℂ U3 (-3)),
      mul_smul (algebraMap ℂ U3 ((b : ℂ) * (-1))),
      mul_smul (algebraMap ℂ U3 ((a : ℂ) * (-2))),
      ← add_smul, ← add_smul, ← map_add, ← map_add]
    congr 2; ring
  have hE1 : ∀ a b : ℕ,
      ιU bE1 • wN a b = if b = 0 then 0 else algebraMap ℂ U3 (-(b : ℂ)) • wN (a + 1) (b - 1) := by
    intro a b; dsimp only [wN]
    have h0 : ιU bE1 • n0 = 0 := by rw [hn0 bE1 hpar.2.2.1]; simp [chiP, bE1, eMat]
    have hneg : ⁅bF12, -bF2⁆ = 0 := by rw [lie_neg, b_F12_F2, neg_zero]
    rw [← mul_smul, ← mul_assoc, ucomm b_E1_F2 a, mul_assoc, uder b_E1_F12 hneg b,
      mul_add, add_smul, ← mul_assoc (ιU bF2 ^ a) (ιU bF12 ^ b) (ιU bE1),
      mul_smul (ιU bF2 ^ a * ιU bF12 ^ b), h0, smul_zero, zero_add]
    by_cases hb : b = 0
    · simp [hb]
    · simp only [if_neg hb, ιU_neg, mul_neg, map_neg]
      have hcomm2 : ιU bF12 ^ (b - 1) * ιU bF2 = ιU bF2 * ιU bF12 ^ (b - 1) := by
        have h21 : ⁅bF2, bF12⁆ = 0 := by rw [← lie_skew, b_F12_F2, neg_zero]
        exact (ucomm h21 (b - 1)).symm
      have halg : -(ιU bF2 ^ a * (algebraMap ℂ U3 (b : ℂ) * (ιU bF2 * ιU bF12 ^ (b - 1)))) =
          -(algebraMap ℂ U3 (b : ℂ)) * (ιU bF2 ^ (a + 1) * ιU bF12 ^ (b - 1)) := by
        rw [← mul_assoc, ← Algebra.commutes (b : ℂ) (ιU bF2 ^ a),
          mul_assoc (algebraMap ℂ U3 (b : ℂ)), ← mul_assoc (ιU bF2 ^ a), ← pow_succ, neg_mul]
      rw [hcomm2, halg, mul_smul]
  have hF1 : ∀ a b : ℕ,
      ιU bF1 • wN a b = if a = 0 then 0 else algebraMap ℂ U3 (-(a : ℂ)) • wN (a - 1) (b + 1) := by
    intro a b; dsimp only [wN]
    have h0 : ιU bF1 • n0 = 0 := by rw [hn0 bF1 hpar.2.2.2.2.2]; simp [chiP, bF1, eMat]
    have h21 : ⁅bF2, -bF12⁆ = 0 := by rw [lie_neg, ← lie_skew, b_F12_F2, neg_zero, neg_zero]
    rw [← mul_smul, ← mul_assoc, uder b_F1_F2 h21 a, add_mul, add_smul,
      mul_assoc (ιU bF2 ^ a), ucomm b_F1_F12 b, ← mul_assoc, mul_smul, h0, smul_zero, zero_add]
    by_cases ha : a = 0
    · simp [ha]
    · simp only [if_neg ha, ιU_neg, mul_neg, neg_mul, neg_smul]
      rw [mul_assoc (algebraMap ℂ U3 _), mul_assoc (ιU bF2 ^ (a - 1)), ← pow_succ',
        mul_smul, ← neg_smul, ← map_neg]
  have hE2 : ∀ a b : ℕ, ιU bE2 • wN a b =
      if a = 0 then 0
      else algebraMap ℂ U3 (-(a : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • wN (a - 1) b := by
    intro a b
    induction a with
    | zero =>
        rw [if_pos rfl]; dsimp only [wN]
        have h0 : ιU bE2 • n0 = 0 := by rw [hn0 bE2 hpar.2.2.2.1]; simp [chiP, bE2, eMat]
        have h1 : ιU bF1 • n0 = 0 := by rw [hn0 bF1 hpar.2.2.2.2.2]; simp [chiP, bF1, eMat]
        have h12 : ⁅bF12, bF1⁆ = 0 := by rw [← lie_skew, b_F1_F12, neg_zero]
        rw [pow_zero, one_mul, ← mul_smul, uder b_E2_F12 h12 b, add_smul, mul_smul, h0,
          smul_zero, zero_add]
        by_cases hb : b = 0
        · simp [hb]
        · simp only [if_neg hb, mul_smul, h1, smul_zero]
    | succ a ih =>
        rw [if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel]
        have hw : ∀ k : ℕ, wN (k + 1) b = ιU bF2 • wN k b := fun k => by
          dsimp only [wN]; rw [pow_succ', mul_assoc, mul_smul]
        rw [hw a, ← mul_smul, ubr bE2 bF2, b_E2_F2, add_smul, mul_smul, ih, hH2 a b]
        cases a with
        | zero =>
            simp only [if_true, smul_zero, zero_add]
            congr 2; push_cast; ring
        | succ a' =>
            simp only [if_neg (Nat.succ_ne_zero a'), Nat.add_sub_cancel]
            have hsc : ιU bF2 • (algebraMap ℂ U3
                (-((a' + 1 : ℕ) : ℂ) * (((a' + 1 : ℕ) : ℂ) + (b : ℂ) + 2)) • wN a' b) =
                algebraMap ℂ U3
                  (-((a' + 1 : ℕ) : ℂ) * (((a' + 1 : ℕ) : ℂ) + (b : ℂ) + 2)) • wN (a' + 1) b := by
              rw [smul_smul, ← Algebra.commutes, ← smul_smul, hw a']
            rw [hsc, ← add_smul, ← map_add]
            congr 2; push_cast; ring
  have hF12_wN : ∀ a b : ℕ, ιU bF12 • wN a b = wN a (b + 1) := fun a b => by
    dsimp only [wN]
    rw [← mul_smul, ← mul_assoc, ucomm b_F12_F2 a, mul_assoc, ← pow_succ', mul_smul]
  have hE12 : ∀ a b : ℕ, ιU bE12 • wN a b =
      if b = 0 then 0
      else algebraMap ℂ U3 (-(b : ℂ) * ((a : ℂ) + (b : ℂ) + 2)) • wN a (b - 1) := by
    intro a b
    induction b with
    | zero =>
        rw [if_pos rfl]; dsimp only [wN]
        have h0 : ιU bE12 • n0 = 0 := by rw [hn0 bE12 hpar.2.2.2.2.1]; simp [chiP, bE12, eMat]
        have h1 : ιU bE1 • n0 = 0 := by rw [hn0 bE1 hpar.2.2.1]; simp [chiP, bE1, eMat]
        have h21 : ⁅bF2, bE1⁆ = 0 := by rw [← lie_skew, b_E1_F2, neg_zero]
        rw [pow_zero, mul_one, ← mul_smul, uder b_E12_F2 h21 a, add_smul, mul_smul, h0,
          smul_zero, zero_add]
        by_cases ha : a = 0
        · simp [ha]
        · simp only [if_neg ha, mul_smul, h1, smul_zero]
    | succ b ih =>
        rw [if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel, ← hF12_wN a b, ← mul_smul,
          ubr bE12 bF12, b_E12_F12, ιU_add, add_smul, add_smul, mul_smul,
          ih, hH1 a b, hH2 a b]
        cases b with
        | zero =>
            simp only [if_true, smul_zero, zero_add, ← add_smul, ← map_add]
            congr 2; push_cast; ring
        | succ b' =>
            simp only [if_neg (Nat.succ_ne_zero b'), Nat.add_sub_cancel]
            have hsc : ιU bF12 • (algebraMap ℂ U3
                (-((b' + 1 : ℕ) : ℂ) * ((a : ℂ) + ((b' + 1 : ℕ) : ℂ) + 2)) • wN a b') =
                algebraMap ℂ U3
                  (-((b' + 1 : ℕ) : ℂ) * ((a : ℂ) + ((b' + 1 : ℕ) : ℂ) + 2)) • wN a (b' + 1) := by
              rw [smul_smul, ← Algebra.commutes, ← smul_smul, hF12_wN a b']
            rw [hsc, ← add_smul, ← add_smul, ← map_add, ← map_add]
            congr 2; push_cast; ring
  have hΦ_gen : ∀ (k : Fin 8) (v : VMod), ιU (sl3Vec k) • ΦC v = ΦC (genOp k v) := by
    intro k v
    let lAct : N →ₗ[ℂ] N :=
      { toFun := fun y => ιU (sl3Vec k) • y
        map_add' := fun a b => smul_add _ a b
        map_smul' := fun c a => by
          dsimp only [RingHom.id_apply]
          change ιU (sl3Vec k) • (algebraMap ℂ U3 c • a) =
            algebraMap ℂ U3 c • (ιU (sl3Vec k) • a)
          rw [smul_smul, ← Algebra.commutes, ← smul_smul] }
    have hlin : lAct ∘ₗ ΦC = ΦC ∘ₗ genOp k := by
      refine Finsupp.lhom_ext' fun ⟨a, b⟩ => LinearMap.ext_ring ?_
      change ιU (sl3Vec k) • ΦC (eV a b) = ΦC (genOp k (eV a b))
      rw [hΦ_eV]
      fin_cases k
      · simp only [sl3Vec, genOp_eV, hH1, hΦ_sm]
      · simp only [sl3Vec, genOp_eV, hH2, hΦ_sm]
      · simp only [sl3Vec, genOp_eV, hE1]
        by_cases hb : b = 0
        · rw [if_pos hb, if_pos hb, map_zero]
        · rw [if_neg hb, if_neg hb, hΦ_sm]
      · simp only [sl3Vec, genOp_eV, hE2]
        by_cases ha : a = 0
        · rw [if_pos ha, if_pos ha, map_zero]
        · rw [if_neg ha, if_neg ha, hΦ_sm]
      · simp only [sl3Vec, genOp_eV, hE12]
        by_cases hb : b = 0
        · rw [if_pos hb, if_pos hb, map_zero]
        · rw [if_neg hb, if_neg hb, hΦ_sm]
      · have hg5 : genOp 5 (eV a b) =
            if a = 0 then 0 else (-(a : ℂ)) • eV (a - 1) (b + 1) := by
          rw [genOp_eV]
        change ιU bF1 • wN a b = ΦC (genOp 5 (eV a b)); rw [hg5, hF1]
        by_cases ha : a = 0
        · rw [if_pos ha, if_pos ha, map_zero]
        · rw [if_neg ha, if_neg ha, hΦ_sm]
      · change ιU bF2 • wN a b = ΦC (genOp 6 (eV a b))
        rw [genOp_eV, hΦ_eV]; dsimp only [wN]; rw [← mul_smul, ← mul_assoc, ← pow_succ']
      · change ιU bF12 • wN a b = ΦC (genOp 7 (eV a b))
        rw [genOp_eV, hΦ_eV, hF12_wN]
    exact congr_arg (fun f : VMod →ₗ[ℂ] N => f v) hlin
  have hΦ_u3 : ∀ (u : U3) (v : MXObj), ΦC (u • v).val = u • ΦC v.val := by
    let S : Subalgebra ℂ U3 :=
      { carrier := {u : U3 | ∀ v : MXObj, ΦC (u • v).val = u • ΦC v.val}
        mul_mem' := fun {u₁ u₂} h₁ h₂ v => by rw [mul_smul, h₁, h₂, mul_smul]
        one_mem' := fun v => by rw [one_smul, one_smul]
        add_mem' := fun {u₁ u₂} h₁ h₂ v => by
          have hav : ((u₁ + u₂) • v).val = (u₁ • v).val + (u₂ • v).val := by rw [add_smul]; rfl
          rw [hav, map_add, h₁, h₂, add_smul]
        zero_mem' := fun v => by
          have hzv : ((0 : U3) • v).val = 0 := by rw [zero_smul]; rfl
          rw [hzv, map_zero, zero_smul]
        algebraMap_mem' := fun c v => by
          have hcv : (algebraMap ℂ U3 c • v).val = c • v.val := by rw [mx_smul_alg]; rfl
          rw [hcv, LinearMap.map_smul]; rfl }
    have htop : S = ⊤ := uea_subalg_eq_top S fun X v => by
      change ΦC (ιU X • v).val = ιU X • ΦC v.val
      have h1 : (ιU X • v).val = ∑ k : Fin 8, sl3Coord X k • genOp k v.val := by
        rw [mx_smul_iota, sl3Lin_eq_sum X, LinearMap.sum_apply]; rfl
      have h2 : ιU X = ∑ k : Fin 8, algebraMap ℂ U3 (sl3Coord X k) * ιU (sl3Vec k) := by
        conv_lhs => rw [sl3_decomp X]
        simp only [Fin.sum_univ_eight, sl3Coord, sl3Vec, ιU_add, ιU_smul, Algebra.smul_def]
      rw [h1, map_sum, h2, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.map_smul, ← hΦ_gen k v.val, mul_smul]; rfl
    intro u; exact (Subalgebra.ext_iff.mp htop u).mpr Algebra.mem_top
  exact ⟨ModuleCat.ofHom
      { toFun := fun v => ΦC v.val
        map_add' := fun a b => ΦC.map_add a.val b.val
        map_smul' := hΦ_u3 },
    by change ΦC (eV 0 0) = n0; rw [hΦ_eV]; simp [wN]⟩

private lemma mx_isParabolicVerma : IsParabolicVerma h3 Δ3 I3 lam3 MX := by
  let act : g3 → ℂ →ₗ[ℂ] ℂ := fun X => chiP X • LinearMap.id
  let ι : ℂ →ₗ[ℂ] MXObj :=
    { toFun := fun c => toMX (c • eV 0 0)
      map_add' := fun a b => by change toMX ((a + b) • eV 0 0) = _; rw [add_smul, map_add]
      map_smul' := fun c a => by
        dsimp only [RingHom.id_apply]
        rw [mx_smul_c]; exact congr_arg toMX (mul_smul c a (eV 0 0)) }
  have hseed : IsSimpleLeviModule h3 Δ3 I3 lam3 ℂ act := by
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b X _ Y _; refine LinearMap.ext_ring ?_; simp [act, chiP]; ring
    · intro X hX Y hY
      obtain ⟨hX21, hX20⟩ := (mem_parabolic_I3_iff X).mp hX
      obtain ⟨hY21, hY20⟩ := (mem_parabolic_I3_iff Y).mp hY
      refine LinearMap.ext_ring ?_
      change chiP ⁅X, Y⁆ * 1 = chiP X * (chiP Y * 1) - chiP Y * (chiP X * 1)
      have h22 : ⁅X, Y⁆.1 2 2 = 0 := by
        change (X.1 * Y.1 - Y.1 * X.1) 2 2 = 0
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
          hX21, hX20, hY21, hY20, zero_mul, zero_add]
        ring
      simp only [chiP, h22]; ring
    · intro X hX; refine LinearMap.ext_ring ?_; simp [act, chiP, nilradical_I3_le X hX]
    · intro W _
      by_cases h0 : W = ⊥
      · exact Or.inl h0
      · refine Or.inr (eq_top_iff.mpr fun z _ => ?_)
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        have h1 : (1 : ℂ) ∈ W := by simpa [inv_mul_cancel₀ hw0] using W.smul_mem w⁻¹ hwW
        simpa using W.smul_mem z h1
    · refine ⟨1, one_ne_zero, fun x => ?_, fun r hr hlevi X hX => ?_⟩
      · have htr : x.1.1 0 0 + x.1.1 1 1 + x.1.1 2 2 = 0 := (mem_sl3_iff x.1.1).mp x.1.2
        simp only [act, chiP, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
          lam3, α1, α2, diagCoord_apply, LinearMap.sub_apply, LinearMap.neg_apply]
        linear_combination htr
      · obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
        rcases (inLeviRoots_I3_iff k).mp hlevi with rfl | rfl
        · have hk0 : rootSubspace h3 (mkRoot 0) = Submodule.span ℂ {rootVec 0} :=
            rootSpace_eq_span 0
          rw [hk0, Submodule.mem_span_singleton] at hX
          obtain ⟨c, rfl⟩ := hX; simp [act, chiP, rootVec, bE1, eMat]
        · exact absurd ((Δ3_isPos_iff 3).mp hr) (by rintro (h | h | h) <;> cases h)
  have hι_eq : ∀ X ∈ parabolicSubspace h3 Δ3 I3, ∀ c : ℂ, (ιU X) • ι c = ι (act X c) := by
    intro X hX c
    obtain ⟨h21, h20⟩ := (mem_parabolic_I3_iff X).mp hX
    change (ιU X) • toMX (c • eV 0 0) = toMX ((chiP X * c) • eV 0 0)
    rw [mx_smul_iota, toMX_val, LinearMap.map_smul, sl3Lin_eq_sum X, LinearMap.sum_apply]
    apply congr_arg toMX
    simp only [Fin.sum_univ_eight, LinearMap.smul_apply, sl3Coord, h21, h20, genOp_eV,
      Fin.isValue, if_true, smul_zero, zero_smul, add_zero, smul_smul, ← add_smul, chiP]
    congr 1; push_cast; ring
  refine ⟨ℂ, inferInstance, inferInstance, act, ι, hseed, hι_eq, fun N φ hφ => ?_⟩
  obtain ⟨Φ, hΦ0⟩ := u3_verma_lift N (φ 1) fun X hX => by
    have h1 := hφ X hX 1
    have hact1 : act X 1 = chiP X • (1 : ℂ) := rfl
    rw [hact1, φ.map_smul] at h1
    exact h1
  refine ⟨Φ, fun c => ?_, fun Ψ hΨ => ?_⟩
  · have hc : (ι c : MXObj) = algebraMap ℂ U3 c • eM 0 0 := toMX_smul c (eV 0 0)
    change Φ.hom (ι c) = φ c
    rw [hc, map_smul, hΦ0]
    exact (φ.map_smul c 1).symm.trans (congr_arg φ (mul_one c))
  · refine ModuleCat.hom_ext (LinearMap.ext fun (v : MXObj) => ?_)
    let ΨL : MXObj →ₗ[U3] N := Ψ.hom
    let ΦL : MXObj →ₗ[U3] N := Φ.hom
    have hΨ0 : ΨL (eM 0 0) = φ 1 := by
      have h1 : ΨL (toMX ((1 : ℂ) • eV 0 0)) = φ 1 := hΨ 1
      rwa [one_smul] at h1
    change ΨL v = ΦL v
    rw [mx_sum_eM v, map_sum ΨL, map_sum ΦL]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mx_pow_F2_F12 p.1 p.2, ← mul_smul, ΨL.map_smul, ΦL.map_smul, hΨ0, hΦ0]

private lemma mx_isSimple_u3 (K : Submodule U3 MXObj) (hK : K ≠ ⊥) : K = ⊤ := by
  obtain ⟨v0, hv0K, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hdown : ∀ (d : ℕ) (v : MXObj), v ∈ K → v ≠ 0 →
      (v.val.support.sup fun p => p.1 + p.2) = d → eM 0 0 ∈ K := by
    intro d
    induction d with
    | zero =>
        intro v hvK hv_ne hd
        have hsupp : v.val.support ⊆ {(0, 0)} := fun p hp => by
          have hle : p.1 + p.2 ≤ 0 := hd ▸ Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
          exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
        have hc0 : v.val (0, 0) ≠ 0 := fun h0 => hv_ne (mx_ext (Finsupp.ext fun p => by
          by_cases hp : p ∈ v.val.support
          · rcases Finset.mem_singleton.mp (hsupp hp) with rfl; exact h0
          · exact Finsupp.notMem_support_iff.mp hp))
        set c0 : ℂ := v.val (0, 0)
        have hveq : v = algebraMap ℂ U3 c0 • eM 0 0 := by
          rw [mx_smul_alg]; apply mx_ext; refine Finsupp.ext fun p => ?_
          change v.val p = (c0 • eV 0 0) p
          by_cases hp : p = (0, 0)
          · subst hp; simp [c0, eV]
          · simp only [Finsupp.coe_smul, Pi.smul_apply, eV, Finsupp.single_apply,
              if_neg (Ne.symm hp), smul_zero]
            exact Finsupp.notMem_support_iff.mp fun hm => hp (Finset.mem_singleton.mp (hsupp hm))
        have h := K.smul_mem (algebraMap ℂ U3 c0⁻¹) hvK
        rwa [hveq, smul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul] at h
    | succ d ih =>
        intro v hvK hv_ne hd
        have hval_ne : v.val ≠ 0 := fun h0 => hv_ne (mx_ext h0)
        obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup v.val.support
          (Finsupp.support_nonempty_iff.mpr hval_ne) (fun q : ℕ × ℕ => q.1 + q.2)
        rw [hd] at hpmax
        have hvp : v.val p ≠ 0 := Finsupp.mem_support_iff.mp hp
        have hsupp_le : ∀ q ∈ v.val.support, q.1 + q.2 ≤ d + 1 := fun q hq =>
          hd ▸ Finset.le_sup (f := fun r : ℕ × ℕ => r.1 + r.2) hq
        by_cases ha : 0 < p.1
        · set w : MXObj := (ιU bE2) • v
          have hwK : w ∈ K := K.smul_mem _ hvK
          have hcoeff : ∀ x y : ℕ, w.val (x, y) =
              -((x + 1 : ℕ) : ℂ) * (((x + 1 : ℕ) : ℂ) + (y : ℂ) + 2) *
                v.val (x + 1, y) := by
            intro x y
            have hwv : w.val = genOp 3 v.val := by
              have := congr_arg MXCarrier.val (mx_smul_iota bE2 v)
              exact this.trans (congr_arg (fun f : Module.End ℂ VMod => f v.val) (sl3Lin_basis 3))
            have hv_sum : v.val = ∑ q ∈ v.val.support, Finsupp.single q (v.val q) :=
              (Finsupp.sum_single v.val).symm
            have hgen_sum : (genOp 3 v.val) (x + 1 - 1, y) =
                -((x + 1 : ℕ) : ℂ) * (((x + 1 : ℕ) : ℂ) + (y : ℂ) + 2) *
                  v.val (x + 1, y) := by
              conv_lhs => rw [hv_sum, map_sum, Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single (x + 1, y)
                (fun q _ hne' => by
                  rw [show Finsupp.single q (v.val q) = v.val q • eV q.1 q.2 from by simp [eV],
                    map_smul, genOp_eV]
                  by_cases hq0 : q.1 = 0
                  · simp [hq0]
                  · have hneq : (x, y) ≠ (q.1 - 1, q.2) := fun h => hne' (Prod.ext
                      (by have := congr_arg Prod.fst h; dsimp at this; omega)
                      (congr_arg Prod.snd h).symm)
                    simp [if_neg hq0, eV, hneq])
                (fun hnot => by simp [Finsupp.notMem_support_iff.mp hnot]),
                show Finsupp.single (x + 1, y) (v.val (x + 1, y)) =
                  v.val (x + 1, y) • eV (x + 1) y from by simp [eV],
                map_smul, genOp_eV, if_neg (Nat.succ_ne_zero x)]
              simp [eV]; ring
            rw [hwv]; simpa only [Nat.add_sub_cancel] using hgen_sum
          have hw_at : w.val (p.1 - 1, p.2) ≠ 0 := by
            rw [hcoeff, show p.1 - 1 + 1 = p.1 from by omega]
            refine mul_ne_zero (mul_ne_zero
              (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) ?_) hvp
            exact_mod_cast (show p.1 + p.2 + 2 ≠ 0 by omega)
          have hw_deg : (w.val.support.sup fun q => q.1 + q.2) = d := by
            refine le_antisymm (Finset.sup_le fun q hq => ?_) ?_
            · have hq0 := Finsupp.mem_support_iff.mp hq
              rw [hcoeff q.1 q.2] at hq0
              have hvq : (q.1 + 1, q.2) ∈ v.val.support :=
                Finsupp.mem_support_iff.mpr fun h => hq0 (by rw [h, mul_zero])
              have := hsupp_le _ hvq; dsimp at this; omega
            · have := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2)
                (Finsupp.mem_support_iff.mpr hw_at)
              dsimp at this; omega
          exact ih w hwK (fun h0 => hw_at (by rw [h0]; rfl)) hw_deg
        · have hb : 0 < p.2 := by omega
          set w : MXObj := (ιU bE12) • v
          have hwK : w ∈ K := K.smul_mem _ hvK
          have hcoeff : ∀ x y : ℕ, w.val (x, y) =
              -((y + 1 : ℕ) : ℂ) * ((x : ℂ) + ((y + 1 : ℕ) : ℂ) + 2) *
                v.val (x, y + 1) := by
            intro x y
            have hwv : w.val = genOp 4 v.val := by
              have := congr_arg MXCarrier.val (mx_smul_iota bE12 v)
              exact this.trans (congr_arg (fun f : Module.End ℂ VMod => f v.val) (sl3Lin_basis 4))
            have hv_sum : v.val = ∑ q ∈ v.val.support, Finsupp.single q (v.val q) :=
              (Finsupp.sum_single v.val).symm
            have hgen_sum : (genOp 4 v.val) (x, y + 1 - 1) =
                -((y + 1 : ℕ) : ℂ) * ((x : ℂ) + ((y + 1 : ℕ) : ℂ) + 2) *
                  v.val (x, y + 1) := by
              conv_lhs => rw [hv_sum, map_sum, Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single (x, y + 1)
                (fun q _ hne' => by
                  rw [show Finsupp.single q (v.val q) = v.val q • eV q.1 q.2 from by simp [eV],
                    map_smul, genOp_eV]
                  by_cases hq0 : q.2 = 0
                  · simp [hq0]
                  · have hneq : (x, y) ≠ (q.1, q.2 - 1) := fun h => hne' (Prod.ext
                      (congr_arg Prod.fst h).symm
                      (by have := congr_arg Prod.snd h; dsimp at this; omega))
                    simp [if_neg hq0, eV, hneq])
                (fun hnot => by simp [Finsupp.notMem_support_iff.mp hnot]),
                show Finsupp.single (x, y + 1) (v.val (x, y + 1)) =
                  v.val (x, y + 1) • eV x (y + 1) from by simp [eV],
                map_smul, genOp_eV, if_neg (Nat.succ_ne_zero y)]
              simp [eV]; ring
            rw [hwv]; simpa only [Nat.add_sub_cancel] using hgen_sum
          have hw_at : w.val (p.1, p.2 - 1) ≠ 0 := by
            rw [hcoeff, show p.2 - 1 + 1 = p.2 from by omega]
            refine mul_ne_zero (mul_ne_zero
              (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) ?_) hvp
            exact_mod_cast (show p.1 + p.2 + 2 ≠ 0 by omega)
          have hw_deg : (w.val.support.sup fun q => q.1 + q.2) = d := by
            refine le_antisymm (Finset.sup_le fun q hq => ?_) ?_
            · have hq0 := Finsupp.mem_support_iff.mp hq
              rw [hcoeff q.1 q.2] at hq0
              have hvq : (q.1, q.2 + 1) ∈ v.val.support :=
                Finsupp.mem_support_iff.mpr fun h => hq0 (by rw [h, mul_zero])
              have := hsupp_le _ hvq; dsimp at this; omega
            · have := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2)
                (Finsupp.mem_support_iff.mpr hw_at)
              dsimp at this; omega
          exact ih w hwK (fun h0 => hw_at (by rw [h0]; rfl)) hw_deg
  have he0 : eM 0 0 ∈ K := hdown _ v0 hv0K hv0_ne rfl
  rw [eq_top_iff]; intro v _
  rw [mx_sum_eM v]
  refine Submodule.sum_mem K fun p _ => ?_
  rw [← mx_pow_F2_F12 p.1 p.2, ← mul_smul]
  exact K.smul_mem _ he0

private lemma simple_in_catO_of_simple_u3 (Z : ParabolicCatO h3 Δ3 I3) [Nontrivial Z.obj]
    (hsimp : ∀ K : Submodule U3 Z.obj, K ≠ ⊥ → K = ⊤) : Simple Z := by
  have := parabolicCatO_containsZero h3 Δ3 I3
  have := parabolicCatO_closedKernels h3 Δ3 I3
  have := parabolicCatO_closedCokernels h3 Δ3 I3
  have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
  refine ⟨fun {Y} f hf => ⟨fun hiso h0 => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z.obj
    have hid : inv f ≫ f = 𝟙 Z := IsIso.inv_hom_id f
    have hid0 : inv f ≫ (0 : Y ⟶ Z) = 𝟙 Z := h0 ▸ hid
    rw [Limits.comp_zero] at hid0
    have hzero : ∀ z : Z.obj, z = 0 := fun z =>
      (congr_arg (fun k : Z ⟶ Z => k.hom.hom z) hid0).symm
    exact hne ((hzero z₁).trans (hzero z₂).symm)
  · have hinj : Function.Injective f.hom.hom := by
      intro y₁ y₂ hy
      let KSub : Submodule U3 Y.obj := LinearMap.ker f.hom.hom
      let KMod : ModuleCat.{0} U3 := ModuleCat.of U3 KSub
      let incM : KMod ⟶ Y.obj := ModuleCat.ofHom KSub.subtype
      have hKO : isInParabolicCatO h3 Δ3 I3 KMod :=
        parabolicCatO_subobject h3 Δ3 I3 incM Subtype.val_injective Y.property
      let inc : (⟨KMod, hKO⟩ : ParabolicCatO h3 Δ3 I3) ⟶ Y := ObjectProperty.homMk incM
      have hcomp : inc ≫ f = (0 : (⟨KMod, hKO⟩ : ParabolicCatO h3 Δ3 I3) ⟶ Y) ≫ f :=
        ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun k => by
          change f.hom.hom k.1 = f.hom.hom 0
          rw [map_zero]; exact k.2
      have hinc0 : inc = 0 := (cancel_mono f).mp hcomp
      have hmem : y₁ - y₂ ∈ KSub := by
        change f.hom.hom (y₁ - y₂) = 0; rw [map_sub, hy, sub_self]
      have hsub0 : y₁ - y₂ = 0 :=
        congr_arg (fun k : (⟨KMod, hKO⟩ : ParabolicCatO h3 Δ3 I3) ⟶ Y => k.hom.hom ⟨y₁ - y₂, hmem⟩)
          hinc0
      exact sub_eq_zero.mp hsub0
    have hrng : LinearMap.range f.hom.hom ≠ ⊥ := fun hbot => h0 <|
      ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun y =>
        (Submodule.mem_bot U3).mp (hbot ▸ LinearMap.mem_range_self f.hom.hom y)
    have hsurj : Function.Surjective f.hom.hom := LinearMap.range_eq_top.mp (hsimp _ hrng)
    let eqv : Y.obj ≃ₗ[U3] Z.obj := LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom eqv.symm.toLinearMap),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext eqv.symm_apply_apply)),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext eqv.apply_symm_apply))⟩

private lemma mx_isSimpleHW : IsSimpleHighestWeight h3 Δ3 I3 lam3 MX := by
  have he0_ne : eM 0 0 ≠ 0 := fun h => by
    have : (eV 0 0) (0, 0) = 0 := Finsupp.ext_iff.mp (congr_arg MXCarrier.val h) (0, 0)
    simp [eV] at this
  have : Nontrivial MX.obj := ⟨⟨eM 0 0, 0, he0_ne⟩⟩
  refine ⟨simple_in_catO_of_simple_u3 MX mx_isSimple_u3, eM 0 0, he0_ne,
    fun x => by
      have h := mx_h3_weight 0 0 x
      simp only [CharP.cast_eq_zero, zero_smul, sub_zero] at h
      exact h,
    fun r hr X hX => ?_⟩
  obtain ⟨k, rfl⟩ := mkRoot_equiv.2 r
  have hk : rootSubspace h3 (mkRoot k) = Submodule.span ℂ {rootVec k} := rootSpace_eq_span k
  rw [hk, Submodule.mem_span_singleton] at hX
  obtain ⟨c, rfl⟩ := hX
  rcases (Δ3_isPos_iff k).mp hr with rfl | rfl | rfl
  · change (ιU (c • sl3Vec 2)) • eM 0 0 = 0
    rw [mx_smul_iota, toMX_val, map_smul, sl3Lin_basis 2, LinearMap.smul_apply, genOp_eV]; simp
  · change (ιU (c • sl3Vec 3)) • eM 0 0 = 0
    rw [mx_smul_iota, toMX_val, map_smul, sl3Lin_basis 3, LinearMap.smul_apply, genOp_eV]; simp
  · change (ιU (c • sl3Vec 4)) • eM 0 0 = 0
    rw [mx_smul_iota, toMX_val, map_smul, sl3Lin_basis 4, LinearMap.smul_apply, genOp_eV]; simp

private def trivAlgHom : U3 →ₐ[ℂ] Module.End ℂ ℂ :=
  letI := LieRing.ofAssociativeRing (A := Module.End ℂ ℂ)
  UniversalEnvelopingAlgebra.lift ℂ (0 : g3 →ₗ⁅ℂ⁆ Module.End ℂ ℂ)

private structure TrivCarrier where
  val : ℂ

private instance : AddCommGroup TrivCarrier where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congr_arg TrivCarrier.mk (add_assoc _ _ _)
  zero_add _ := congr_arg TrivCarrier.mk (zero_add _)
  add_zero _ := congr_arg TrivCarrier.mk (add_zero _)
  add_comm _ _ := congr_arg TrivCarrier.mk (add_comm _ _)
  neg_add_cancel _ := congr_arg TrivCarrier.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congr_arg TrivCarrier.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg TrivCarrier.mk (zero_nsmul _)
  nsmul_succ n _ := congr_arg TrivCarrier.mk (succ_nsmul _ n)
  zsmul_zero' _ := congr_arg TrivCarrier.mk (zero_zsmul _)
  zsmul_succ' n _ := congr_arg TrivCarrier.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congr_arg TrivCarrier.mk (SubNegMonoid.zsmul_neg' n _)

private instance : Module U3 TrivCarrier where
  smul u a := ⟨trivAlgHom u a.val⟩
  one_smul a := congr_arg TrivCarrier.mk (by rw [map_one]; rfl)
  mul_smul u v a := congr_arg TrivCarrier.mk (by rw [map_mul]; rfl)
  smul_zero u := congr_arg TrivCarrier.mk (map_zero _)
  smul_add u a b := congr_arg TrivCarrier.mk (map_add _ _ _)
  add_smul u v a := congr_arg TrivCarrier.mk (by rw [map_add]; rfl)
  zero_smul a := congr_arg TrivCarrier.mk (by rw [map_zero]; rfl)

private def TrivObj : ModuleCat.{0} U3 := ModuleCat.of U3 TrivCarrier

private lemma triv_iota (X : g3) (z : TrivObj) : (ιU X) • z = 0 := by
  let _ := LieRing.ofAssociativeRing (A := Module.End ℂ ℂ)
  cases z; refine congr_arg TrivCarrier.mk ?_
  change trivAlgHom (ιU X) _ = 0
  rw [trivAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

private lemma triv_alg (c : ℂ) (z : TrivObj) :
    (algebraMap ℂ U3 c) • z = (⟨c * z.val⟩ : TrivCarrier) := by
  cases z; refine congr_arg TrivCarrier.mk ?_
  change trivAlgHom (algebraMap ℂ U3 c) _ = c * _
  rw [AlgHom.commutes]; rfl

private lemma triv_in_catO : isInParabolicCatO h3 Δ3 I3 TrivObj := by
  let oneT : TrivObj := (⟨1⟩ : TrivCarrier)
  refine ⟨⟨⟨{oneT}, eq_top_iff.mpr fun z _ => ?_⟩⟩, ?_, fun _ => ?_⟩
  · have hz : z = (algebraMap ℂ U3 z.val) • oneT := by
      cases z; rw [triv_alg]; exact congr_arg TrivCarrier.mk (mul_one _).symm
    rw [hz]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
  · rw [eq_top_iff]; intro z _
    refine Submodule.subset_span ⟨0, fun x => ?_⟩
    rw [LinearMap.zero_apply, zero_smul]; exact triv_iota x.1 z
  · refine ⟨⊤, ?_, Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top⟩
    have : Module.Finite ℂ TrivObj :=
      ⟨⟨{oneT}, eq_top_iff.mpr fun w _ => by
        have hw : w = w.val • oneT := by
          change w = (algebraMap ℂ U3 w.val) • oneT
          cases w; rw [triv_alg]; exact congr_arg TrivCarrier.mk (mul_one _).symm
        rw [hw]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))⟩⟩
    infer_instance

private def LW' : ParabolicCatO h3 Δ3 I3 := ⟨TrivObj, triv_in_catO⟩

private lemma lw'_isSimpleHW : IsSimpleHighestWeight h3 Δ3 I3 0 LW' := by
  let oneT : TrivObj := (⟨1⟩ : TrivCarrier)
  have hone : oneT ≠ 0 := fun h => one_ne_zero (congr_arg TrivCarrier.val h)
  have : Nontrivial LW'.obj := ⟨⟨oneT, 0, hone⟩⟩
  have hsimp : ∀ K : Submodule U3 TrivObj, K ≠ ⊥ → K = ⊤ := fun K hK => by
    obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hwv : TrivCarrier.val w ≠ 0 := fun h => hw0 (by cases w; exact congr_arg TrivCarrier.mk h)
    refine eq_top_iff.mpr fun z _ => ?_
    have hmem := K.smul_mem (algebraMap ℂ U3 (TrivCarrier.val z * (TrivCarrier.val w)⁻¹)) hwK
    have heq : (algebraMap ℂ U3 (TrivCarrier.val z * (TrivCarrier.val w)⁻¹)) • w = z := by
      rw [triv_alg]; cases z
      exact congr_arg TrivCarrier.mk (by rw [mul_assoc, inv_mul_cancel₀ hwv, mul_one])
    rwa [heq] at hmem
  have hwt : ∀ x : h3, (UniversalEnvelopingAlgebra.ι ℂ x.1) • (oneT : LW'.obj) =
      (0 : Module.Dual ℂ h3) x • (oneT : LW'.obj) := fun x => by
    change ιU x.1 • oneT = (0 : ℂ) • oneT
    rw [zero_smul]; exact triv_iota x.1 oneT
  exact ⟨simple_in_catO_of_simple_u3 LW' hsimp, oneT, hone, hwt,
    fun _ _ X _ => triv_iota X oneT⟩

/-! ### Section 5: Evaluation of `dim_ℂ Ext^0_{O^{p_{I3}}}` and Disproof of `main` -/

private lemma mx_bH2_eM0 : (ιU bH2) • eM 0 0 = algebraMap ℂ U3 (-3) • eM 0 0 := by
  change (ιU cH2.1) • eM 0 0 = _
  rw [mx_h3_weight 0 0 cH2]
  change algebraMap ℂ U3 _ • eM 0 0 = algebraMap ℂ U3 (-3) • eM 0 0
  congr 2; simp [lam3, α1, α2, cH2, bH2, eMat]; norm_num

private lemma ext0_MX_MX :
    have := parabolicCatO_containsZero h3 Δ3 I3
    have := parabolicCatO_closedKernels h3 Δ3 I3
    have := parabolicCatO_closedCokernels h3 Δ3 I3
    have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
    parabolicExtDim h3 Δ3 I3 MX MX 0 = 1 := by
  have := parabolicCatO_containsZero h3 Δ3 I3
  have := parabolicCatO_closedKernels h3 Δ3 I3
  have := parabolicCatO_closedCokernels h3 Δ3 I3
  have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
  let _ := HasDerivedCategory.standard (ParabolicCatO h3 Δ3 I3)
  have := hasExt_of_hasDerivedCategory (ParabolicCatO h3 Δ3 I3)
  change Module.rank ℂ (Abelian.Ext MX MX 0) = 1
  let e0 : Abelian.Ext MX MX 0 ≃ₗ[ℂ] (MX ⟶ MX) := Abelian.Ext.linearEquiv₀
  let endEquiv : ℂ ≃ₗ[ℂ] (MX ⟶ MX) :=
    { toFun := fun c => c • 𝟙 MX
      map_add' := fun a b => add_smul a b (𝟙 MX)
      map_smul' := fun a b => mul_smul a b (𝟙 MX)
      invFun := fun f => (f.hom.hom (eM 0 0)).val (0, 0)
      left_inv := fun c => by
        change MXCarrier.val (algebraMap ℂ U3 c • eM 0 0) (0, 0) = c
        rw [mx_smul_alg, toMX_val, toMX_val]; simp [eV]
      right_inv := fun f => by
        let fL : MXObj →ₗ[U3] MXObj := f.hom.hom
        set u : MXObj := fL (eM 0 0)
        have hH2 : (ιU bH2) • u = algebraMap ℂ U3 (-3) • u := by
          rw [← fL.map_smul, mx_bH2_eM0, fL.map_smul]
        have hu_other : ∀ p : ℕ × ℕ, p ≠ (0, 0) → u.val p = 0 := fun ⟨a, b⟩ hp => by
          have hc2 : ((-3 : ℂ) - 2 * (a : ℂ) - (b : ℂ)) * u.val (a, b) =
              (-3 : ℂ) * u.val (a, b) := by
            have h := congr_arg (fun v : MXObj => v.val (a, b)) hH2
            rw [mx_smul_iota, show bH2 = sl3Vec 1 from rfl, sl3Lin_basis 1, mx_smul_alg] at h
            change (genOp 1 u.val) (a, b) = (-3 : ℂ) * u.val (a, b) at h
            have hu_sum : u.val = ∑ q ∈ u.val.support, Finsupp.single q (u.val q) :=
              (Finsupp.sum_single u.val).symm
            have hterm : (genOp 1 u.val) (a, b) =
                ((-3 : ℂ) - 2 * (a : ℂ) - (b : ℂ)) * u.val (a, b) := by
              conv_lhs => rw [hu_sum, map_sum, Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single (a, b)
                (fun q _ hq => by
                  rw [show Finsupp.single q (u.val q) = u.val q • eV q.1 q.2 from by simp [eV],
                    map_smul, genOp_eV]
                  simp [eV, Finsupp.single_eq_of_ne (Ne.symm hq)])
                (fun hnot => by simp [Finsupp.notMem_support_iff.mp hnot]),
                show Finsupp.single (a, b) (u.val (a, b)) = u.val (a, b) • eV a b from by
                  simp [eV], map_smul, genOp_eV]
              simp [eV]; ring
            exact hterm.symm.trans h
          have hsum : (2 * (a : ℂ) + (b : ℂ)) * u.val (a, b) = 0 := by linear_combination -hc2
          have hne : (2 * (a : ℂ) + (b : ℂ)) ≠ 0 := by
            exact_mod_cast (show 2 * a + b ≠ 0 from fun h => hp (Prod.ext (by omega) (by omega)))
          exact (mul_eq_zero.mp hsum).resolve_left hne
        have hu_eq : u = algebraMap ℂ U3 (u.val (0, 0)) • eM 0 0 := by
          rw [mx_smul_alg, toMX_val]; apply mx_ext; rw [toMX_val]
          refine Finsupp.ext fun p => ?_
          by_cases hp : p = (0, 0)
          · subst hp; simp [eV]
          · rw [hu_other p hp]
            simp only [Finsupp.coe_smul, Pi.smul_apply, eV, Finsupp.single_apply,
              if_neg (Ne.symm hp), smul_zero]
        refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (v : MXObj) => ?_))
        let gL : MXObj →ₗ[U3] MXObj := ((u.val (0, 0)) • (𝟙 MXObj : MXObj ⟶ MXObj)).hom
        have hg0 : gL (eM 0 0) = fL (eM 0 0) := hu_eq.symm
        change gL v = fL v
        rw [mx_sum_eM v, map_sum gL, map_sum fL]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mx_pow_F2_F12 p.1 p.2, ← mul_smul, gL.map_smul, fL.map_smul, hg0] }
  have h1 := LinearEquiv.lift_rank_eq (e0.trans endEquiv.symm)
  simp only [Module.rank_self, Cardinal.lift_one] at h1
  exact Cardinal.lift_inj.mp (h1.trans Cardinal.lift_one.symm)

private lemma ext0_MX_LW' :
    have := parabolicCatO_containsZero h3 Δ3 I3
    have := parabolicCatO_closedKernels h3 Δ3 I3
    have := parabolicCatO_closedCokernels h3 Δ3 I3
    have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
    parabolicExtDim h3 Δ3 I3 MX LW' 0 = 0 := by
  have := parabolicCatO_containsZero h3 Δ3 I3
  have := parabolicCatO_closedKernels h3 Δ3 I3
  have := parabolicCatO_closedCokernels h3 Δ3 I3
  have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
  let _ := HasDerivedCategory.standard (ParabolicCatO h3 Δ3 I3)
  have := hasExt_of_hasDerivedCategory (ParabolicCatO h3 Δ3 I3)
  change Module.rank ℂ (Abelian.Ext MX LW' 0) = 0
  let e0 : Abelian.Ext MX LW' 0 ≃ₗ[ℂ] (MX ⟶ LW') := Abelian.Ext.linearEquiv₀
  have : Subsingleton (MX ⟶ LW') := Subsingleton.intro fun f₁ f₂ => by
    suffices hzero : ∀ f : MX ⟶ LW', f = 0 by rw [hzero f₁, hzero f₂]
    intro f
    let fL : MXObj →ₗ[U3] TrivObj := f.hom.hom
    have hf0 : fL (eM 0 0) = 0 := by
      have h1 := congr_arg fL mx_bH2_eM0
      rw [fL.map_smul, fL.map_smul, triv_iota, triv_alg] at h1
      have h2 := congr_arg TrivCarrier.val h1
      have h0 : TrivCarrier.val (fL (eM 0 0)) = 0 :=
        (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)
      cases h : fL (eM 0 0)
      rw [h] at h0; exact congr_arg TrivCarrier.mk h0
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (v : MXObj) => ?_))
    change fL v = 0
    rw [mx_sum_eM v, map_sum fL]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← mx_pow_F2_F12 p.1 p.2, ← mul_smul, fL.map_smul, hf0, smul_zero]
  have : Subsingleton (Abelian.Ext MX LW' 0) := e0.toEquiv.subsingleton
  exact rank_subsingleton' ℂ (Abelian.Ext MX LW' 0)

theorem disproof_main : ¬ (type_of% @OMA.S_mo_315460.main) := by
  intro hmain
  have := parabolicCatO_containsZero h3 Δ3 I3
  have := parabolicCatO_closedKernels h3 Δ3 I3
  have := parabolicCatO_closedCokernels h3 Δ3 I3
  have := parabolicCatO_closedFiniteProducts h3 Δ3 I3
  have hle := hmain g3 h3 Δ3 I3 I3_subset μ3 μ3_antidominant
    ws1 1 1 (ws2 * ws1) ws1_longest one_mem_minCoset one_mem_minCoset ws21_mem_minCoset
    bruhat_ws1_w0 MX MX LW'
    (dot_ws1_eq.symm ▸ mx_isParabolicVerma)
    (dot_ws1_eq.symm ▸ mx_isSimpleHW)
    (dot_w0_eq.symm ▸ lw'_isSimpleHW)
    0
  rw [ext0_MX_MX, ext0_MX_LW'] at hle
  exact not_le.mpr zero_lt_one hle

end

end Disproof_mo_315460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315460.main) :=
  Disproof_mo_315460.disproof_main
