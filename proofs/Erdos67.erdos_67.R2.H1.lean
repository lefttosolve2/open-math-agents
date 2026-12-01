import OMAReductions.R_Erdos67_erdos_67_R2
import Mathlib

/-!
Lower bound `2 ≤ C` on homogeneous discrepancy (via finite sign check up to 12) and
extraction of a normalized idempotent dilation limit via an Ellis-Numakura idempotent
ultrafilter on `(ℕ+, *)` with Hindman finite-product recurrence.
-/

namespace OMA.P_Erdos67_R2_H1

open Filter Finset Set

private lemma sgn_val (b : Bool) :
    (if b then (1 : ℤ) else -1) = 1 ∨ (if b then (1 : ℤ) else -1) = -1 := by
  cases b <;> simp

private lemma two_le_C {f : ℕ → Bool} {C : ℝ}
    (hC : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)| ≤ C) :
    2 ≤ C := by
  by_contra! hlt
  let s : ℕ → ℤ := fun n => if f n then 1 else -1
  have hb : ∀ d m : ℕ, 0 < d → 0 < m →
      -1 ≤ ∑ k ∈ Finset.Icc 1 m, s (k * d) ∧ ∑ k ∈ Finset.Icc 1 m, s (k * d) ≤ 1 := by
    intro d m hd hm
    have h1 := hC d m hd hm
    have hcast :
        ((∑ k ∈ Finset.Icc 1 m, s (k * d) : ℤ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1) := by
      push_cast [s]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases f (k * d) <;> simp
    rw [← hcast] at h1
    have h2 : |((∑ k ∈ Finset.Icc 1 m, s (k * d) : ℤ) : ℝ)| < 2 := lt_of_le_of_lt h1 hlt
    have h3 : |∑ k ∈ Finset.Icc 1 m, s (k * d)| < 2 := by exact_mod_cast h2
    rw [abs_lt] at h3
    omega
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hIcc8 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have hIcc10 : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  have e12 := hb 1 2 (by decide) (by decide)
  have e22 := hb 2 2 (by decide) (by decide)
  have e14 := hb 1 4 (by decide) (by decide)
  have e32 := hb 3 2 (by decide) (by decide)
  have e16 := hb 1 6 (by decide) (by decide)
  have e24 := hb 2 4 (by decide) (by decide)
  have e18 := hb 1 8 (by decide) (by decide)
  have e52 := hb 5 2 (by decide) (by decide)
  have e34 := hb 3 4 (by decide) (by decide)
  have e26 := hb 2 6 (by decide) (by decide)
  have e110 := hb 1 10 (by decide) (by decide)
  simp only [hIcc2, hIcc4, hIcc6, hIcc8, hIcc10, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
    Nat.reduceEqDiff, or_self, not_false_eq_true, mul_one, Nat.reduceMul] at e12 e22 e14 e32 e16 e24 e18 e52 e34 e26 e110
  have h1 := sgn_val (f 1)
  have h2 := sgn_val (f 2)
  have h3 := sgn_val (f 3)
  have h4 := sgn_val (f 4)
  have h5 := sgn_val (f 5)
  have h6 := sgn_val (f 6)
  have h7 := sgn_val (f 7)
  have h8 := sgn_val (f 8)
  have h9 := sgn_val (f 9)
  have h10 := sgn_val (f 10)
  have h12 := sgn_val (f 12)
  change s 1 = 1 ∨ s 1 = -1 at h1
  change s 2 = 1 ∨ s 2 = -1 at h2
  change s 3 = 1 ∨ s 3 = -1 at h3
  change s 4 = 1 ∨ s 4 = -1 at h4
  change s 5 = 1 ∨ s 5 = -1 at h5
  change s 6 = 1 ∨ s 6 = -1 at h6
  change s 7 = 1 ∨ s 7 = -1 at h7
  change s 8 = 1 ∨ s 8 = -1 at h8
  change s 9 = 1 ∨ s 9 = -1 at h9
  change s 10 = 1 ∨ s 10 = -1 at h10
  change s 12 = 1 ∨ s 12 = -1 at h12
  omega

private def umul (u v : Ultrafilter ℕ+) : Ultrafilter ℕ+ :=
  u.bind (fun x => v.map (fun y => x * y))

private lemma mem_umul {u v : Ultrafilter ℕ+} {A : Set ℕ+} :
    A ∈ umul u v ↔ {x : ℕ+ | {y : ℕ+ | x * y ∈ A} ∈ v} ∈ u :=
  Iff.rfl

private lemma umul_assoc (u v w : Ultrafilter ℕ+) :
    umul (umul u v) w = umul u (umul v w) := by
  ext A
  simp only [mem_umul, Set.mem_ofPred_eq, mul_assoc]

private lemma continuous_umul_left (v : Ultrafilter ℕ+) :
    Continuous (fun u : Ultrafilter ℕ+ => umul u v) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨s, rfl⟩
  have heq :
      (fun u : Ultrafilter ℕ+ => umul u v) ⁻¹' {u : Ultrafilter ℕ+ | s ∈ u} =
        {u : Ultrafilter ℕ+ | {x : ℕ+ | {y : ℕ+ | x * y ∈ s} ∈ v} ∈ u} := by
    ext u
    exact mem_umul
  rw [heq]
  exact ultrafilter_isOpen_basic _

private def divSet (D : ℕ) : Set ℕ+ :=
  {a : ℕ+ | 2 ≤ (a : ℕ) ∧ D ∣ (a : ℕ)}

private def Kset : Set (Ultrafilter ℕ+) :=
  {u | ∀ D : ℕ, 0 < D → divSet D ∈ u}

private lemma isClosed_Kset : IsClosed Kset := by
  have h : Kset = ⋂ (D : ℕ), ⋂ (_ : 0 < D), {u : Ultrafilter ℕ+ | divSet D ∈ u} := by
    ext u
    simp [Kset]
  rw [h]
  exact isClosed_iInter fun D => isClosed_iInter fun _ => ultrafilter_isClosed_basic (divSet D)

private lemma Kset_nonempty : Kset.Nonempty := by
  let S : Set (Set ℕ+) := {t | ∃ D : ℕ, 0 < D ∧ t = divSet D}
  let F : Filter ℕ+ := Filter.generate S
  have hne : F.NeBot := by
    rw [Filter.generate_neBot_iff]
    intro Y hYsub hYfin
    classical
    let Dprod : ℕ := ∏ t ∈ hYfin.toFinset, if h : ∃ D : ℕ, 0 < D ∧ t = divSet D then Classical.choose h else 1
    have hDpos : 0 < Dprod := by
      refine Finset.prod_pos fun t _ => ?_
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · decide
    let a : ℕ+ := ⟨2 * Dprod, by omega⟩
    refine ⟨a, ?_⟩
    intro t htY
    have htS : t ∈ S := hYsub htY
    obtain ⟨D, hDpos', htEq⟩ := htS
    have hmem : t ∈ hYfin.toFinset := hYfin.mem_toFinset.mpr htY
    have hex : ∃ D' : ℕ, 0 < D' ∧ t = divSet D' := ⟨D, hDpos', htEq⟩
    let D' := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hdiv : D' ∣ Dprod := by
      have hdvd := Finset.dvd_prod_of_mem
        (fun s => if h : ∃ D : ℕ, 0 < D ∧ s = divSet D then Classical.choose h else 1) hmem
      simpa [hex, D'] using hdvd
    rw [hspec.2]
    refine ⟨?_, dvd_mul_of_dvd_right hdiv 2⟩
    change 2 ≤ 2 * Dprod
    omega
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le F
  refine ⟨u, fun D hD => hu ?_⟩
  exact Filter.mem_generate_of_mem ⟨D, hD, rfl⟩

private lemma Kset_mul {u v : Ultrafilter ℕ+} (hu : u ∈ Kset) (hv : v ∈ Kset) :
    umul u v ∈ Kset := by
  intro D hD
  rw [mem_umul]
  refine Filter.mem_of_superset (hu D hD) ?_
  intro x hx
  refine Filter.mem_of_superset (hv D hD) ?_
  intro y hy
  refine ⟨?_, ?_⟩
  · change 2 ≤ (x : ℕ) * (y : ℕ)
    have hx2 : 2 ≤ (x : ℕ) := hx.1
    have hy1 : 1 ≤ (y : ℕ) := y.pos
    nlinarith
  · change D ∣ (x : ℕ) * (y : ℕ)
    exact dvd_mul_of_dvd_left hx.2 _

private lemma compact_chain_sInter_nonempty {c : Set (Set (Ultrafilter ℕ+))}
    (_hne : c.Nonempty) (hchain : IsChain (· ⊆ ·) c)
    (hclosed : ∀ s ∈ c, IsClosed s) (hnonempty : ∀ s ∈ c, s.Nonempty) :
    (⋂₀ c).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcover : (Set.univ : Set (Ultrafilter ℕ+)) ⊆ ⋃ s ∈ c, sᶜ := by
    intro u _
    by_contra hu
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hu
    have hmem : u ∈ ⋂₀ c := hu
    rw [hemp] at hmem
    exact hmem
  obtain ⟨t, htSub, htFin, htCov⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun s hs => (hclosed s hs).isOpen_compl) hcover
  classical
  let tf : Finset (Set (Ultrafilter ℕ+)) := htFin.toFinset
  have htfSub : (↑tf : Set (Set (Ultrafilter ℕ+))) ⊆ c := by
    intro s hs
    exact htSub (htFin.mem_toFinset.mp (Finset.mem_coe.mp hs))
  have hmin : ∀ (F : Finset (Set (Ultrafilter ℕ+))), F.Nonempty → (↑F : Set (Set (Ultrafilter ℕ+))) ⊆ c →
      ∃ m ∈ F, ∀ s ∈ F, m ⊆ s := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert a F ha ih =>
      intro _ hsub
      by_cases hF : F.Nonempty
      · obtain ⟨m, hmF, hmmin⟩ := ih hF (by
          intro s hs; exact hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs)))
        have haC : a ∈ c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
        have hmC : m ∈ c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmF))
        rcases hchain.total haC hmC with ham | hma
        · refine ⟨a, Finset.mem_insert_self a F, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hsF
          · exact Subset.rfl
          · exact ham.trans (hmmin s hsF)
        · refine ⟨m, Finset.mem_insert_of_mem hmF, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hsF
          · exact hma
          · exact hmmin s hsF
      · rw [Finset.not_nonempty_iff_eq_empty] at hF
        subst hF
        exact ⟨a, Finset.mem_singleton_self a, fun s hs => by
          rw [Finset.mem_singleton.mp hs]⟩
  by_cases htEmpty : tf.Nonempty
  · obtain ⟨m, hmt, hmmin⟩ := hmin tf htEmpty htfSub
    obtain ⟨u, hum⟩ := hnonempty m (htfSub (Finset.mem_coe.mpr hmt))
    have huCov : u ∈ ⋃ s ∈ t, sᶜ := htCov (Set.mem_univ u)
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at huCov
    obtain ⟨s, hst, hus⟩ := huCov
    exact hus (hmmin s (htFin.mem_toFinset.mpr hst) hum)
  · rw [Finset.not_nonempty_iff_eq_empty] at htEmpty
    obtain ⟨u, _⟩ := Kset_nonempty
    have huCov : u ∈ ⋃ s ∈ t, sᶜ := htCov (Set.mem_univ u)
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at huCov
    obtain ⟨s, hst, _⟩ := huCov
    have hsMem : s ∈ tf := htFin.mem_toFinset.mpr hst
    rw [htEmpty] at hsMem
    exact Finset.notMem_empty s hsMem

private lemma exists_idempotent_in_Kset : ∃ p ∈ Kset, umul p p = p := by
  let 𝒮 : Set (Set (Ultrafilter ℕ+)) :=
    {S | S ⊆ Kset ∧ S.Nonempty ∧ IsClosed S ∧ ∀ x ∈ S, ∀ y ∈ S, umul x y ∈ S}
  have hKmem : Kset ∈ 𝒮 := ⟨Subset.rfl, Kset_nonempty, isClosed_Kset, fun _ hx _ hy => Kset_mul hx hy⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hch hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · obtain ⟨s0, hs0⟩ := hcne
      exact (Set.sInter_subset_of_mem hs0).trans (hcS hs0).1
    · exact compact_chain_sInter_nonempty hcne hch
        (fun s hs => (hcS hs).2.2.1) (fun s hs => (hcS hs).2.1)
    · exact isClosed_sInter fun s hs => (hcS hs).2.2.1
    · intro x hx y hy s hs
      exact (hcS hs).2.2.2 x (hx s hs) y (hy s hs)
  obtain ⟨M, hMK, hMmin⟩ := zorn_superset_nonempty 𝒮 hchain Kset hKmem
  have hMmem : M ∈ 𝒮 := hMmin.prop
  obtain ⟨_, hMne, hMcl, hMmul⟩ := hMmem
  obtain ⟨p, hpM⟩ := hMne
  let Mp : Set (Ultrafilter ℕ+) := (fun x => umul x p) '' M
  have hMpSub : Mp ⊆ M := by
    rintro _ ⟨x, hxM, rfl⟩
    exact hMmul x hxM p hpM
  have hMpMem : Mp ∈ 𝒮 := by
    refine ⟨hMpSub.trans hMK, ⟨umul p p, p, hpM, rfl⟩, ?_, ?_⟩
    · exact (hMcl.isCompact.image (continuous_umul_left p)).isClosed
    · rintro _ ⟨x, hxM, rfl⟩ _ ⟨y, hyM, rfl⟩
      refine ⟨umul (umul x p) y, hMmul _ (hMmul x hxM p hpM) y hyM, ?_⟩
      exact umul_assoc (umul x p) y p
  have hMpEq : Mp = M := hMmin.eq_of_le hMpMem hMpSub
  have hpInMp : p ∈ Mp := hMpEq.symm ▸ hpM
  obtain ⟨q, hqM, hqp⟩ := hpInMp
  let T : Set (Ultrafilter ℕ+) := {x ∈ M | umul x p = p}
  have hTSub : T ⊆ M := fun _ hx => hx.1
  have hTMem : T ∈ 𝒮 := by
    refine ⟨hTSub.trans hMK, ⟨q, hqM, hqp⟩, ?_, ?_⟩
    · exact hMcl.inter (isClosed_singleton.preimage (continuous_umul_left p))
    · intro x hx y hy
      refine ⟨hMmul x hx.1 y hy.1, ?_⟩
      rw [umul_assoc, hy.2, hx.2]
  have hTEq : T = M := hMmin.eq_of_le hTMem hTSub
  have hpInT : p ∈ T := hTEq.symm ▸ hpM
  exact ⟨p, hMK hpM, hpInT.2⟩

private noncomputable def dil (u : Ultrafilter ℕ+) (h : ℕ → Bool) (n : ℕ) : Bool :=
  @decide ({a : ℕ+ | h (n * (a : ℕ)) = true} ∈ u) (Classical.propDecidable _)

private lemma dil_eq_true_iff (u : Ultrafilter ℕ+) (h : ℕ → Bool) (n : ℕ) :
    dil u h n = true ↔ {a : ℕ+ | h (n * (a : ℕ)) = true} ∈ u := by
  simp [dil]

private lemma dil_eq_self_mem (u : Ultrafilter ℕ+) (h : ℕ → Bool) (n : ℕ) :
    {a : ℕ+ | h (n * (a : ℕ)) = dil u h n} ∈ u := by
  cases hb : dil u h n
  · have hnot : {a : ℕ+ | h (n * (a : ℕ)) = true} ∉ u := by
      intro hmem
      have ht := (dil_eq_true_iff u h n).mpr hmem
      rw [hb] at ht
      exact Bool.false_ne_true ht
    have hcomp : {a : ℕ+ | h (n * (a : ℕ)) = true}ᶜ ∈ u :=
      Ultrafilter.compl_mem_iff_notMem.mpr hnot
    refine Filter.mem_of_superset hcomp fun a ha => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true] at ha
    exact ha
  · exact (dil_eq_true_iff u h n).mp hb

private lemma dil_umul (u v : Ultrafilter ℕ+) (h : ℕ → Bool) :
    dil u (dil v h) = dil (umul u v) h := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [dil_eq_true_iff, dil_eq_true_iff, mem_umul]
  have heq :
      {x : ℕ+ | dil v h (n * (x : ℕ)) = true} =
        {x : ℕ+ | {y : ℕ+ | h (n * ((x * y : ℕ+) : ℕ)) = true} ∈ v} := by
    ext x
    simp only [Set.mem_ofPred_eq, dil_eq_true_iff, PNat.mul_coe, mul_assoc]
  rw [heq]
  exact Iff.rfl

private lemma dil_not (u : Ultrafilter ℕ+) (h : ℕ → Bool) :
    dil u (fun n => !(h n)) = fun n => !(dil u h n) := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [dil_eq_true_iff, Bool.not_eq_true']
  have h1 :
      {a : ℕ+ | (!(h (n * (a : ℕ)))) = true} = {a : ℕ+ | h (n * (a : ℕ)) = true}ᶜ := by
    ext a
    simp
  rw [h1, Ultrafilter.compl_mem_iff_notMem, ← dil_eq_true_iff, Bool.not_eq_true]

private def starSet (p : Ultrafilter ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {x ∈ A | {y : ℕ+ | x * y ∈ A} ∈ p}

private lemma starSet_mem {p : Ultrafilter ℕ+} (hidem : umul p p = p)
    {A : Set ℕ+} (hA : A ∈ p) : starSet p A ∈ p := by
  have h2 : {x : ℕ+ | {y : ℕ+ | x * y ∈ A} ∈ p} ∈ p := by
    rw [← mem_umul, hidem]
    exact hA
  exact Filter.inter_mem hA h2

private lemma starSet_mul_mem {p : Ultrafilter ℕ+} (hidem : umul p p = p)
    {A : Set ℕ+} {x : ℕ+} (hx : x ∈ starSet p A) :
    {y : ℕ+ | x * y ∈ starSet p A} ∈ p := by
  let S : Set ℕ+ := {y : ℕ+ | x * y ∈ A}
  have hS : S ∈ p := hx.2
  refine Filter.mem_of_superset (starSet_mem hidem hS) ?_
  intro y hy
  refine ⟨hy.1, ?_⟩
  have hsub : {z : ℕ+ | y * z ∈ S} = {z : ℕ+ | (x * y) * z ∈ A} := by
    ext z
    simp [S, mul_assoc]
  rw [← hsub]
  exact hy.2

private lemma div_ge_mem {p : Ultrafilter ℕ+} (hpK : p ∈ Kset) (M D : ℕ) (hD : 0 < D) :
    {a : ℕ+ | M ≤ (a : ℕ) ∧ D ∣ (a : ℕ)} ∈ p := by
  let D' : ℕ := max M 1 * D
  have hD' : 0 < D' := Nat.mul_pos (by omega) hD
  refine Filter.mem_of_superset (hpK D' hD') ?_
  intro a ha
  have hdvd : D' ∣ (a : ℕ) := ha.2
  have hle : D' ≤ (a : ℕ) := Nat.le_of_dvd a.pos hdvd
  have hMD' : M ≤ D' := by
    dsimp [D']
    calc M ≤ max M 1 := le_max_left _ _
      _ = max M 1 * 1 := (mul_one _).symm
      _ ≤ max M 1 * D := Nat.mul_le_mul_left _ hD
  exact ⟨le_trans hMD' hle, dvd_trans (dvd_mul_left D _) hdvd⟩

private lemma hindman_seq {p : Ultrafilter ℕ+} (hpK : p ∈ Kset) (hidem : umul p p = p)
    {g : ℕ → Bool} (hfix : dil p g = g)
    (F : ℕ → Finset ℕ) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (L : ∀ j : ℕ, (Fin j → ℕ+) → ℕ) :
    ∃ b : ℕ → ℕ+,
      (∀ j : ℕ, L j (fun i : Fin j => b i.val) ≤ (b j : ℕ) ∧ D j ∣ (b j : ℕ)) ∧
      ∀ (J : Finset ℕ), J.Nonempty → ∀ n : ℕ, (∀ j ∈ J, n ∈ F j) →
        g (n * ∏ j ∈ J, (b j : ℕ)) = g n := by
  classical
  let A : ℕ → Set ℕ+ := fun n => {a : ℕ+ | g (n * (a : ℕ)) = g n}
  have hAmem : ∀ n : ℕ, A n ∈ p := by
    intro n
    have h := dil_eq_self_mem p g n
    rw [hfix] at h
    exact h
  let Inv (m : ℕ) (seq : Fin m → ℕ+) : Prop :=
    (∀ j : Fin m,
        L j.val (fun i : Fin j.val => seq ⟨i.val, lt_trans i.isLt j.isLt⟩) ≤ (seq j : ℕ) ∧
        D j.val ∣ (seq j : ℕ)) ∧
    (∀ J : Finset (Fin m), J.Nonempty → ∀ n : ℕ,
        (∀ j ∈ J, n ∈ F j.val) → (∏ j ∈ J, seq j) ∈ starSet p (A n))
  let Prefix (m : ℕ) := {seq : Fin m → ℕ+ // Inv m seq}
  have extend : ∀ (m : ℕ) (x : Prefix m),
      ∃ y : Prefix (m + 1), ∀ i : Fin m, y.val i.castSucc = x.val i := by
    intro m x
    let S1 : Set ℕ+ := {a : ℕ+ | L m x.val ≤ (a : ℕ) ∧ D m ∣ (a : ℕ)}
    have hS1 : S1 ∈ p := div_ge_mem hpK (L m x.val) (D m) (hD m)
    let S2 : Set ℕ+ := ⋂ n ∈ F m, starSet p (A n)
    have hS2 : S2 ∈ p := by
      exact (Filter.biInter_finset_mem (F m)).mpr fun n _ => starSet_mem hidem (hAmem n)
    let pairs : Finset (ℕ × Finset (Fin m)) :=
      (F m ×ˢ (Finset.univ : Finset (Fin m)).powerset).filter
        (fun q => q.2.Nonempty ∧ ∀ j ∈ q.2, q.1 ∈ F j.val)
    let S3 : Set ℕ+ := ⋂ q ∈ pairs, {y : ℕ+ | (∏ j ∈ q.2, x.val j) * y ∈ starSet p (A q.1)}
    have hS3 : S3 ∈ p := by
      refine (Filter.biInter_finset_mem pairs).mpr fun q hq => ?_
      obtain ⟨_, hqne, hqF⟩ := Finset.mem_filter.mp hq
      exact starSet_mul_mem hidem (x.property.2 q.2 hqne q.1 hqF)
    have hInter : S1 ∩ (S2 ∩ S3) ∈ p := Filter.inter_mem hS1 (Filter.inter_mem hS2 hS3)
    obtain ⟨a, ha1, ha2, ha3⟩ := Ultrafilter.nonempty_of_mem hInter
    let seq' : Fin (m + 1) → ℕ+ := Fin.snoc x.val a
    have hInv' : Inv (m + 1) seq' := by
      constructor
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [seq', Fin.snoc_last, Fin.val_last]
          have harg :
              (fun i : Fin m => seq' ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self m)⟩) = x.val := by
            funext i
            exact Fin.snoc_castSucc (α := fun _ => ℕ+) a x.val i
          change L m (fun i : Fin m => seq' ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self m)⟩) ≤ (a : ℕ) ∧
            D m ∣ (a : ℕ)
          rw [harg]
          exact ha1
        · intro i
          simp only [seq', Fin.snoc_castSucc, Fin.val_castSucc]
          have harg :
              (fun k : Fin i.val =>
                  seq' ⟨k.val, lt_trans k.isLt (lt_trans i.isLt (Nat.lt_succ_self m))⟩) =
                (fun k : Fin i.val => x.val ⟨k.val, lt_trans k.isLt i.isLt⟩) := by
            funext k
            exact Fin.snoc_castSucc (α := fun _ => ℕ+) a x.val ⟨k.val, lt_trans k.isLt i.isLt⟩
          change L i.val
              (fun k : Fin i.val =>
                seq' ⟨k.val, lt_trans k.isLt (lt_trans i.isLt (Nat.lt_succ_self m))⟩) ≤ (x.val i : ℕ) ∧
            D i.val ∣ (x.val i : ℕ)
          rw [harg]
          exact x.property.1 i
      · intro J hJne n hnF
        let J0 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ J)
        have hJ0mem : ∀ i : Fin m, i ∈ J0 ↔ i.castSucc ∈ J := by
          intro i
          simp [J0]
        by_cases hlast : Fin.last m ∈ J
        · have hJeq : J = insert (Fin.last m) (J0.image Fin.castSucc) := by
            ext k
            simp only [Finset.mem_insert, Finset.mem_image, hJ0mem]
            refine Fin.lastCases ?_ ?_ k
            · simp [hlast]
            · intro i
              constructor
              · intro hiJ
                right
                exact ⟨i, hiJ, rfl⟩
              · rintro (habs | ⟨j, hjJ, hji⟩)
                · exact ((Fin.castSucc_ne_last i) habs).elim
                · rw [← hji]; exact hjJ
          have hnotmem : Fin.last m ∉ J0.image Fin.castSucc := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro i _
            exact Fin.castSucc_ne_last i
          have hprod : ∏ j ∈ J, seq' j = (∏ i ∈ J0, x.val i) * a := by
            rw [hJeq, Finset.prod_insert hnotmem,
              Finset.prod_image (fun i _ j _ hij => Fin.castSucc_inj.mp hij)]
            simp only [seq', Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
          rw [hprod]
          have hnFm : n ∈ F m := hnF (Fin.last m) hlast
          by_cases hJ0ne : J0.Nonempty
          · have hJ0F : ∀ i ∈ J0, n ∈ F i.val := by
              intro i hi
              simpa using hnF i.castSucc ((hJ0mem i).mp hi)
            have hqmem : (n, J0) ∈ pairs := by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hnFm, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
                  hJ0ne, hJ0F⟩
            exact Set.mem_iInter₂.mp ha3 (n, J0) hqmem
          · rw [Finset.not_nonempty_iff_eq_empty] at hJ0ne
            rw [hJ0ne, Finset.prod_empty, one_mul]
            exact Set.mem_iInter₂.mp ha2 n hnFm
        · have hJeq : J = J0.image Fin.castSucc := by
            ext k
            simp only [Finset.mem_image, hJ0mem]
            refine Fin.lastCases ?_ ?_ k
            · constructor
              · intro h; exact (hlast h).elim
              · rintro ⟨i, _, hi⟩; exact ((Fin.castSucc_ne_last i) hi).elim
            · intro i
              constructor
              · intro hi; exact ⟨i, hi, rfl⟩
              · rintro ⟨j, hj, hji⟩; rw [← hji]; exact hj
          have hJ0ne : J0.Nonempty := by
            obtain ⟨k, hk⟩ := hJne
            rw [hJeq] at hk
            obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hk
            exact ⟨i, hi⟩
          have hJ0F : ∀ i ∈ J0, n ∈ F i.val := by
            intro i hi
            simpa using hnF i.castSucc ((hJ0mem i).mp hi)
          have hprod : ∏ j ∈ J, seq' j = ∏ i ∈ J0, x.val i := by
            rw [hJeq, Finset.prod_image (fun i _ j _ hij => Fin.castSucc_inj.mp hij)]
            refine Finset.prod_congr rfl fun i _ => Fin.snoc_castSucc (α := fun _ => ℕ+) a x.val i
          rw [hprod]
          exact x.property.2 J0 hJ0ne n hJ0F
    exact ⟨⟨seq', hInv'⟩, fun i => Fin.snoc_castSucc (α := fun _ => ℕ+) a x.val i⟩
  let pref : ∀ m : ℕ, Prefix m :=
    Nat.rec
      ⟨fun i => Fin.elim0 i,
        ⟨fun i => Fin.elim0 i, fun J hJne => by
          obtain ⟨i, _⟩ := hJne; exact Fin.elim0 i⟩⟩
      (fun m prev => Classical.choose (extend m prev))
  have hstep : ∀ (m : ℕ) (i : Fin m), (pref (m + 1)).val i.castSucc = (pref m).val i :=
    fun m i => Classical.choose_spec (extend m (pref m)) i
  let b : ℕ → ℕ+ := fun j => (pref (j + 1)).val (Fin.last j)
  have hagree : ∀ (m j : ℕ) (hj : j < m), (pref m).val ⟨j, hj⟩ = b j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hjm : j = m
      · subst hjm
        rfl
      · have hjlt : j < m := by omega
        have h1 : (⟨j, hj⟩ : Fin (m + 1)) = (⟨j, hjlt⟩ : Fin m).castSucc := rfl
        rw [h1, hstep m ⟨j, hjlt⟩, ih j hjlt]
  refine ⟨b, ?_, ?_⟩
  · intro j
    have hprop := (pref (j + 1)).property.1 (Fin.last j)
    have harg :
        (fun i : Fin j => (pref (j + 1)).val ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self j)⟩) =
          (fun i : Fin j => b i.val) := by
      funext i
      exact hagree (j + 1) i.val (lt_trans i.isLt (Nat.lt_succ_self j))
    simpa [b, harg] using hprop
  · intro J hJne n hnF
    let m : ℕ := J.sup id + 1
    have hlt : ∀ j ∈ J, j < m := fun j hj =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    let J' : Finset (Fin m) := J.attach.image (fun j => ⟨j.val, hlt j.val j.property⟩)
    have hJ'ne : J'.Nonempty := by
      obtain ⟨j, hj⟩ := hJne
      exact ⟨⟨j, hlt j hj⟩, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hJ'F : ∀ k ∈ J', n ∈ F k.val := by
      intro k hk
      obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hk
      exact hnF j hj
    have hmem := (pref m).property.2 J' hJ'ne n hJ'F
    have hprod_eq : (∏ k ∈ J', (pref m).val k : ℕ+) = ∏ j ∈ J, b j := by
      have hinj : Set.InjOn (fun j : {x // x ∈ J} => (⟨j.val, hlt j.val j.property⟩ : Fin m))
          (J.attach : Set {x // x ∈ J}) := by
        intro a _ b' _ hab
        exact Subtype.ext (congrArg Fin.val hab)
      rw [Finset.prod_image hinj]
      calc ∏ x ∈ J.attach, (pref m).val ⟨x.val, hlt x.val x.property⟩
          = ∏ x ∈ J.attach, b x.val :=
            Finset.prod_congr rfl fun x _ => hagree m x.val (hlt x.val x.property)
        _ = ∏ j ∈ J, b j := Finset.prod_attach J b
    have hprod_nat : ((∏ k ∈ J', (pref m).val k : ℕ+) : ℕ) = ∏ j ∈ J, (b j : ℕ) := by
      rw [hprod_eq]
      exact map_prod PNat.coeMonoidHom b J
    have hA : (∏ k ∈ J', (pref m).val k) ∈ A n := hmem.1
    change g (n * ((∏ k ∈ J', (pref m).val k : ℕ+) : ℕ)) = g n at hA
    rwa [hprod_nat] at hA

end OMA.P_Erdos67_R2_H1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2.H1 := by
  intro f C hC
  refine ⟨OMA.P_Erdos67_R2_H1.two_le_C hC, ?_⟩
  obtain ⟨p, hpK, hidem⟩ := OMA.P_Erdos67_R2_H1.exists_idempotent_in_Kset
  let g0 : ℕ → Bool := OMA.P_Erdos67_R2_H1.dil p f
  let g : ℕ → Bool := if g0 1 then g0 else fun n => !(g0 n)
  have hg1 : g 1 = true := by
    dsimp [g]
    cases h : g0 1 <;> simp [h]
  have hg0fix : OMA.P_Erdos67_R2_H1.dil p g0 = g0 := by
    dsimp [g0]
    rw [OMA.P_Erdos67_R2_H1.dil_umul, hidem]
  have hgfix : OMA.P_Erdos67_R2_H1.dil p g = g := by
    dsimp [g]
    split_ifs
    · exact hg0fix
    · rw [OMA.P_Erdos67_R2_H1.dil_not, hg0fix]
  have hgC : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)| ≤ C := by
    intro d m hd hm
    have hmem : (⋂ k ∈ Finset.Icc 1 m, {a : ℕ+ | f ((k * d) * (a : ℕ)) = g0 (k * d)}) ∈ p :=
      (Filter.biInter_finset_mem (Finset.Icc 1 m)).mpr fun k _ =>
        OMA.P_Erdos67_R2_H1.dil_eq_self_mem p f (k * d)
    obtain ⟨a, ha⟩ := Ultrafilter.nonempty_of_mem hmem
    have ha' : ∀ k ∈ Finset.Icc 1 m, f (k * (d * (a : ℕ))) = g0 (k * d) := by
      intro k hk
      have h := Set.mem_iInter₂.mp ha k hk
      simpa [mul_assoc] using h
    have hda : 0 < d * (a : ℕ) := Nat.mul_pos hd a.pos
    have hfbound := hC (d * (a : ℕ)) m hda hm
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 m, (if g0 (k * d) then (1 : ℝ) else -1) =
          ∑ k ∈ Finset.Icc 1 m, (if f (k * (d * (a : ℕ))) then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ha' k hk]
    dsimp [g]
    split_ifs
    · rw [hsum_eq]; exact hfbound
    · have hneg :
          (∑ k ∈ Finset.Icc 1 m, (if !(g0 (k * d)) then (1 : ℝ) else -1)) =
            -(∑ k ∈ Finset.Icc 1 m, (if g0 (k * d) then (1 : ℝ) else -1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        cases g0 (k * d) <;> norm_num
      rw [hneg, abs_neg, hsum_eq]
      exact hfbound
  refine ⟨g, hg1, hgC, ?_, ?_⟩
  · intro F D hD
    obtain ⟨b, hb1, hb2⟩ := OMA.P_Erdos67_R2_H1.hindman_seq hpK hidem hgfix
      (fun _ => F) (fun _ => D) (fun _ => hD) (fun _ _ => 2)
    refine ⟨fun j => (b j : ℕ), fun j => hb1 j, fun J hJne n hnF => ?_⟩
    exact hb2 J hJne n (fun _ _ => hnF)
  · obtain ⟨b, hb1, hb2⟩ := OMA.P_Erdos67_R2_H1.hindman_seq hpK hidem hgfix
      (fun j => Finset.range (j + 2))
      (fun j => (j + 1).factorial)
      (fun j => Nat.factorial_pos (j + 1))
      (fun j prev => 2 * ∏ i : Fin j, (prev i : ℕ))
    refine ⟨fun j => (b j : ℕ), ?_, ?_⟩
    · intro j
      have h := hb1 j
      have hprod : (∏ i : Fin j, (b i.val : ℕ)) = ∏ i ∈ Finset.range j, (b i : ℕ) :=
        (Fin.prod_univ_eq_prod_range (fun i => (b i : ℕ)) j)
      rw [hprod] at h
      exact h
    · intro n J hJ
      by_cases hJne : J.Nonempty
      · exact hb2 J hJne n (fun j hj => Finset.mem_range.mpr (by have := hJ j hj; omega))
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        simp [hJne]
