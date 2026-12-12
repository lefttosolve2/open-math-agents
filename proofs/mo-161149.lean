import OMAStatements.S_mo_161149
import Mathlib

open OMA.S_mo_161149
open Topology

lemma z2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  have hdec : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  exact hdec a h

lemma z2_neg (a : ZMod 2) : -a = a := by
  have hdec : ∀ b : ZMod 2, -b = b := by decide
  exact hdec a

lemma z2_sub (a b : ZMod 2) : a - b = a + b := by
  have hdec : ∀ x y : ZMod 2, x - y = x + y := by decide
  exact hdec a b

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  have hdec : ∀ b : ZMod 2, b + b = 0 := by decide
  exact hdec a

noncomputable def eb (i : ℕ) : V := Finsupp.single i 1

lemma eb_add_self (i : ℕ) : eb i + eb i = 0 := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [eb, Finsupp.add_apply, z2_add_self]
  · simp [eb, Finsupp.add_apply, Finsupp.single_apply, hk]

lemma coeff_eq_one_of_mem {x : V} {i : ℕ} (hi : i ∈ x.support) : x i = 1 :=
  z2_eq_one (Finsupp.mem_support_iff.mp hi)

lemma proj_apply (ι : FiniteIndexNormalAddSubgroup V) (k : Khat) :
    proj ι k = k.1 ι := rfl

lemma qmap_mk' {ι κ : FiniteIndexNormalAddSubgroup V} (h : ι ≤ κ) (x : V) :
    qmap h (QuotientAddGroup.mk x) = QuotientAddGroup.mk x :=
  QuotientAddGroup.map_mk ι.toAddSubgroup κ.toAddSubgroup (AddMonoidHom.id V)
    (fun y hy => h hy) x

lemma proj_iota (ι : FiniteIndexNormalAddSubgroup V) (x : V) :
    proj ι (iota x) = QuotientAddGroup.mk x := rfl

lemma continuous_proj (ι : FiniteIndexNormalAddSubgroup V) :
    Continuous (proj ι) :=
  (continuous_apply ι).comp continuous_subtype_val

lemma exists_finset_nhds_subset (k : Khat) {U : Set Khat} (hU : U ∈ 𝓝 k) :
    ∃ s : Finset (FiniteIndexNormalAddSubgroup V),
      {k' | ∀ ι ∈ s, proj ι k' = proj ι k} ⊆ U := by
  obtain ⟨kv, km⟩ := k
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, t, ht, htW⟩ := hW
  refine ⟨I, ?_⟩
  intro k' hk'
  apply hWU
  apply htW
  intro ι hι
  have hxi : kv ι ∈ t ι := mem_of_mem_nhds (ht ι)
  have hkk : k'.1 ι = kv ι := hk' ι hι
  rw [hkk]
  exact hxi

lemma exists_le_finset (s : Finset (FiniteIndexNormalAddSubgroup V)) :
    ∃ N : FiniteIndexNormalAddSubgroup V, ∀ ι ∈ s, N ≤ ι := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨NS (fun _ => 0), fun ι hι => by simp at hι⟩
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N ⊓ a, fun ι hι => ?_⟩
    simp only [Finset.mem_insert] at hι
    rcases hι with rfl | hι
    · exact inf_le_right
    · exact le_trans inf_le_left (hN ι hι)

lemma mem_of_proj_eq_zero {N ι : FiniteIndexNormalAddSubgroup V} (h : N ≤ ι)
    {x : V} (hx : x ∈ N.toAddSubgroup) : QuotientAddGroup.mk x = (0 : V ⧸ ι.toAddSubgroup) :=
  (QuotientAddGroup.eq_zero_iff x).mpr (h hx)

lemma dense_iota : DenseRange iota := by
  intro k
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨s, hs⟩ := exists_finset_nhds_subset k hU
  obtain ⟨N, hN⟩ := exists_le_finset s
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective N.toAddSubgroup (proj N k)
  refine ⟨iota v, hs ?_, ⟨v, rfl⟩⟩
  intro ι hι
  have hcomp : qmap (hN ι hι) (proj N k) = proj ι k := k.2 (hN ι hι)
  have hv' : QuotientAddGroup.mk v = proj N k := hv
  calc proj ι (iota v) = qmap (hN ι hι) (proj N k) := by
        rw [proj_iota, ← hv', qmap_mk']
    _ = proj ι k := hcomp

lemma c0_zero_left (y : V) : c0 0 y = 0 := by
  simp [c0]

lemma c0_zero_right (x : V) : c0 x 0 = 0 := by
  simp only [c0, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i _
  simp

lemma c0_add_left (x₁ x₂ y : V) : c0 (x₁ + x₂) y = c0 x₁ y + c0 x₂ y :=
  Finsupp.sum_add_index (fun i _ => by simp) (fun i _ a b => by by_cases hi : Even i <;> simp [hi, add_mul])

lemma c0_add_right (x y₁ y₂ : V) : c0 x (y₁ + y₂) = c0 x y₁ + c0 x y₂ := by
  simp only [c0, Finsupp.sum, Finsupp.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Even i <;> simp [hi, mul_add]

lemma c0_single_single (a b : ℕ) :
    c0 (eb a) (eb b) = if Even a ∧ b = a + 1 then 1 else 0 := by
  have h1 : (fun i xi => xi * (if Even i then (eb b) (i + 1) else 0)) a 0 = 0 := by simp
  show Finsupp.sum (Finsupp.single a (1 : ZMod 2)) _ = _
  rw [Finsupp.sum_single_index h1]
  by_cases ha : Even a <;> by_cases hb : b = a + 1 <;>
    simp [eb, ha, hb, Finsupp.single_apply]

lemma not_even_two_mul_add_one (i : ℕ) : ¬ Even (2 * i + 1) := by
  rintro ⟨r, hr⟩
  omega

lemma c0_even_odd (a b : ℕ) :
    c0 (eb (2 * a)) (eb (2 * b + 1)) = if a = b then 1 else 0 := by
  rw [c0_single_single]
  by_cases h : a = b
  · subst h
    simp [even_two_mul]
  · have hne : ¬ (2 * b + 1 = 2 * a + 1) := by omega
    have h' : b ≠ a := Ne.symm h
    simp [h, h', even_two_mul, hne]

lemma c0_odd_left (a b : ℕ) : c0 (eb (2 * a + 1)) (eb b) = 0 := by
  rw [c0_single_single]
  simp [not_even_two_mul_add_one]

lemma c0_cocycle : Cocycle2 (fun _ a => a) c0 := by
  intro x y z
  simp only [z2_sub, c0_add_left, c0_add_right]
  ring_nf
  simp [mul_two, z2_add_self]

lemma exists_mem_c0_ne (N : AddSubgroup V) [N.FiniteIndex] :
    ∃ x ∈ N, ∃ y ∈ N, c0 x y ≠ c0 y x := by
  classical
  let π : V →+ V ⧸ N := QuotientAddGroup.mk' N
  let f : ℕ → (V ⧸ N) × (V ⧸ N) := fun i => (π (eb (2 * i)), π (eb (2 * i + 1)))
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hp
  obtain ⟨t, htsub, htcard⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨i1, i2, i3, h12, h13, h23, ht_eq⟩ := Finset.card_eq_three.mp htcard
  have hi1t : i1 ∈ t := by rw [ht_eq]; simp
  have hi2t : i2 ∈ t := by rw [ht_eq]; simp
  have hi3t : i3 ∈ t := by rw [ht_eq]; simp
  have hmem : ∀ i ∈ t, f i = p := by
    intro i hi
    have hti := htsub (Finset.mem_coe.mpr hi)
    exact Set.mem_singleton_iff.mp hti
  have hpat1 : ∀ i ∈ t, π (eb (2 * i)) = π (eb (2 * i1)) := by
    intro i hi
    have e := (hmem i hi).trans (hmem i1 hi1t).symm
    exact congrArg Prod.fst e
  have hpat2 : ∀ i ∈ t, π (eb (2 * i + 1)) = π (eb (2 * i1 + 1)) := by
    intro i hi
    have e := (hmem i hi).trans (hmem i1 hi1t).symm
    exact congrArg Prod.snd e
  have hπ0 : ∀ {m : ℕ}, π (eb m) + π (eb m) = 0 := by
    intro m
    rw [← map_add, eb_add_self, map_zero]
  refine ⟨eb (2 * i1) + eb (2 * i2), ?_, eb (2 * i1 + 1) + eb (2 * i3 + 1), ?_, ?_⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    show π (eb (2 * i1) + eb (2 * i2)) = 0
    rw [map_add, hpat1 i2 hi2t]
    exact hπ0
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    show π (eb (2 * i1 + 1) + eb (2 * i3 + 1)) = 0
    rw [map_add, hpat2 i3 hi3t]
    exact hπ0
  · have hxy : c0 (eb (2 * i1) + eb (2 * i2)) (eb (2 * i1 + 1) + eb (2 * i3 + 1)) = 1 := by
      simp only [c0_add_left, c0_add_right]
      rw [c0_even_odd, c0_even_odd, c0_even_odd, c0_even_odd]
      simp [h13, Ne.symm h12, h23]
    have hyx : c0 (eb (2 * i1 + 1) + eb (2 * i3 + 1)) (eb (2 * i1) + eb (2 * i2)) = 0 := by
      simp [c0_add_left, c0_add_right, c0_odd_left]
    rw [hxy, hyx]
    exact one_ne_zero

lemma exists_fin_cont_trivial (B : Type) [AddCommGroup B] [Finite B]
    (ρ : Khat → B → B) (hρ : IsFinCont B ρ) :
    ∃ N : FiniteIndexNormalAddSubgroup V, ∀ x ∈ N.toAddSubgroup, ∀ b, ρ (iota x) b = b := by
  obtain ⟨h0, hadd, hact, hopen⟩ := hρ
  have hUopen : IsOpen (⋂ b : B, {k | ρ k b = b}) :=
    isOpen_iInter_of_finite (fun b => hopen b)
  have h0mem : (0 : Khat) ∈ ⋂ b : B, {k | ρ k b = b} :=
    Set.mem_iInter.mpr fun b => h0 b
  have hU : (⋂ b : B, {k | ρ k b = b}) ∈ 𝓝 (0 : Khat) := hUopen.mem_nhds h0mem
  obtain ⟨s, hs⟩ := exists_finset_nhds_subset 0 hU
  obtain ⟨N, hN⟩ := exists_le_finset s
  refine ⟨N, fun x hx b => ?_⟩
  have hmem : iota x ∈ ⋂ b : B, {k | ρ k b = b} := by
    apply hs
    intro ι hι
    rw [proj_iota, map_zero]
    exact mem_of_proj_eq_zero (hN ι hι) hx
  exact Set.mem_iInter.mp hmem b

lemma no_finite_replacement (B : Type) [AddCommGroup B] [Finite B]
    (ρ : Khat → B → B) (hρ : IsFinCont B ρ)
    (i : ZMod 2 →+ B) (hi : Function.Injective i) (heq : ∀ k a, ρ k (i a) = i a) :
    ¬ Coboundary2 (fun x b => ρ (iota x) b) (fun x y => i (c0 x y)) := by
  rintro ⟨b, hb⟩
  obtain ⟨N, hN⟩ := exists_fin_cont_trivial B ρ hρ
  obtain ⟨x, hx, y, hy, hne⟩ := exists_mem_c0_ne N.toAddSubgroup
  have e1 := hb x y
  have e2 := hb y x
  dsimp only at e1 e2
  rw [hN x hx (b y)] at e1
  rw [hN y hy (b x), add_comm y x] at e2
  have heq2 : i (c0 x y) = i (c0 y x) := by
    rw [e1, e2]
    abel
  exact hne (hi heq2)

lemma c0_not_in_image (z : Khat → Khat → ZMod 2)
    (hzcont : Continuous (fun p : Khat × Khat => z p.1 p.2))
    (hzcoc : Cocycle2 (fun _ a => a) z) :
    ¬ Coboundary2 (fun _ a => a) (fun x y => c0 x y - z (iota x) (iota y)) := by
  classical
  rintro ⟨b, hb⟩
  have hopen : IsOpen ((fun p : Khat × Khat => z p.1 p.2) ⁻¹' {z 0 0}) :=
    (isOpen_discrete _).preimage hzcont
  have hmem : ((0, 0) : Khat × Khat) ∈ (fun p : Khat × Khat => z p.1 p.2) ⁻¹' {z 0 0} := rfl
  have hnhds : ((fun p : Khat × Khat => z p.1 p.2) ⁻¹' {z 0 0}) ∈ 𝓝 ((0, 0) : Khat × Khat) :=
    hopen.mem_nhds hmem
  rw [nhds_prod_eq] at hnhds
  obtain ⟨t1, ht1, t2, ht2, htsub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨s1, hs1⟩ := exists_finset_nhds_subset 0 ht1
  obtain ⟨s2, hs2⟩ := exists_finset_nhds_subset 0 ht2
  obtain ⟨N, hN⟩ := exists_le_finset (s1 ∪ s2)
  obtain ⟨x, hx, y, hy, hne⟩ := exists_mem_c0_ne N.toAddSubgroup
  have key : ∀ {a b : V}, a ∈ N.toAddSubgroup → b ∈ N.toAddSubgroup →
      z (iota a) (iota b) = z 0 0 := by
    intro a b ha hb
    have h1 : iota a ∈ t1 := by
      apply hs1
      intro ι hι
      rw [proj_iota, map_zero]
      exact mem_of_proj_eq_zero (hN ι (Finset.mem_union_left s2 hι)) ha
    have h2 : iota b ∈ t2 := by
      apply hs2
      intro ι hι
      rw [proj_iota, map_zero]
      exact mem_of_proj_eq_zero (hN ι (Finset.mem_union_right s1 hι)) hb
    have hxy : (iota a, iota b) ∈ t1 ×ˢ t2 := ⟨h1, h2⟩
    have hpre := htsub hxy
    exact hpre
  have hzxy : z (iota x) (iota y) = z 0 0 := key hx hy
  have hzyx : z (iota y) (iota x) = z 0 0 := key hy hx
  have e1 := hb x y
  have e2 := hb y x
  dsimp only at e1 e2
  rw [hzxy] at e1
  rw [hzyx, add_comm y x] at e2
  have heq2 : c0 x y - z 0 0 = c0 y x - z 0 0 := by
    rw [e1, e2]
    abel
  have hcontra : c0 x y = c0 y x := by
    have h2 := congrArg (· + z 0 0) heq2
    simpa using h2
  exact hne hcontra

lemma rhoAprime_val (k : Khat) (f : ↥Aprime) :
    (rhoAprime k f).1 = fun t => f.1 (t + k) := rfl

lemma rhoAprime_zero (f : ↥Aprime) : rhoAprime 0 f = f := by
  apply Subtype.ext
  funext t
  simp [rhoAprime_val]

lemma rhoAprime_add_apply (k₁ k₂ : Khat) (f : ↥Aprime) :
    rhoAprime (k₁ + k₂) f = rhoAprime k₁ (rhoAprime k₂ f) := by
  apply Subtype.ext
  funext t
  simp only [rhoAprime_val]
  rw [add_assoc]

lemma rhoAprime_add (k : Khat) (f g : ↥Aprime) :
    rhoAprime k (f + g) = rhoAprime k f + rhoAprime k g := by
  apply Subtype.ext
  funext t
  simp [rhoAprime_val, Pi.add_apply]

lemma rhoAprime_smul (k : Khat) (a : ZMod 2) (f : ↥Aprime) :
    rhoAprime k (a • f) = a • rhoAprime k f := by
  apply Subtype.ext
  funext t
  simp [rhoAprime_val, Pi.smul_apply]

lemma rhoAprime_iA (k : Khat) (a : ZMod 2) : rhoAprime k (iA a) = iA a := by
  apply Subtype.ext
  funext t
  rfl

lemma iA_val (a : ZMod 2) (k : Khat) : (iA a).1 k = a := rfl

lemma phiOf_apply (s : ℕ → ZMod 2) (x : V) :
    phiOf s x = Finsupp.sum x (fun i xi => xi * s i) := rfl

lemma evalS_iota (s : ℕ → ZMod 2) (x : V) : evalS s (iota x) = phiOf s x := by
  have hmk : ∀ x : V, (QuotientAddGroup.lift (NS s).toAddSubgroup (phiOf s)
      (fun x hx => hx)) (QuotientAddGroup.mk x) = phiOf s x :=
    fun x => QuotientAddGroup.lift_mk _ _ x
  simpa only [evalS, AddMonoidHom.comp_apply, proj_iota] using hmk x

lemma phiOf_add_s (s₁ s₂ : ℕ → ZMod 2) (x : V) :
    phiOf (s₁ + s₂) x = phiOf s₁ x + phiOf s₂ x := by
  simp only [phiOf_apply, Finsupp.sum, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]

lemma continuous_evalS (s : ℕ → ZMod 2) : Continuous (evalS s) := by
  have h1 : Continuous (⇑(QuotientAddGroup.lift (NS s).toAddSubgroup (phiOf s)
      (fun x hx => hx))) := continuous_of_discreteTopology
  exact h1.comp (continuous_proj (NS s))

lemma eq_of_iota_eq {f g : Khat → ZMod 2} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (iota x) = g (iota x)) (k : Khat) : f k = g k := by
  have hclosed : IsClosed {k | f k = g k} := isClosed_eq hf hg
  have hsub : closure (Set.range ⇑iota) ⊆ {k | f k = g k} :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x) hclosed
  exact hsub (dense_iota k)

lemma evalS_add_apply (s₁ s₂ : ℕ → ZMod 2) (k : Khat) :
    evalS (s₁ + s₂) k = evalS s₁ k + evalS s₂ k := by
  apply eq_of_iota_eq (continuous_evalS _) ((continuous_evalS _).add (continuous_evalS _))
  intro x
  simp only [Pi.add_apply]
  rw [evalS_iota, evalS_iota, evalS_iota, phiOf_add_s]

lemma isOpen_of_subgroup_le {H K : AddSubgroup Khat} (hle : H ≤ K)
    (hH : IsOpen (H : Set Khat)) : IsOpen (K : Set Khat) := by
  have hK : (K : Set Khat) = ⋃ x ∈ K, (fun y => x + y) '' H := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop]
    constructor
    · intro hy
      exact ⟨y, hy, 0, H.zero_mem, by simp⟩
    · rintro ⟨x, hx, h, hh, rfl⟩
      exact K.add_mem hx (hle hh)
  rw [hK]
  apply isOpen_biUnion
  intro x _
  exact (Homeomorph.addLeft x).isOpen_image.mpr hH

def stabA (f : ↥Aprime) : AddSubgroup Khat where
  carrier := {k | rhoAprime k f = f}
  add_mem' := by
    intro a b ha hb
    show rhoAprime (a + b) f = f
    rw [rhoAprime_add_apply, hb, ha]
  zero_mem' := rhoAprime_zero f
  neg_mem' := by
    intro k hk
    show rhoAprime (-k) f = f
    calc rhoAprime (-k) f = rhoAprime (-k) (rhoAprime k f) := by rw [hk]
      _ = rhoAprime ((-k) + k) f := (rhoAprime_add_apply (-k) k f).symm
      _ = f := by rw [neg_add_cancel]; exact rhoAprime_zero f

lemma Aprime_continuous : ∀ f : ↥Aprime, IsOpen {k | rhoAprime k f = f} := by
  intro f
  obtain ⟨f, hf⟩ := f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with hf | hf
    · have hfeq : f = fun _ => (1 : ZMod 2) := hf
      subst hfeq
      show IsOpen {k | rhoAprime k (⟨fun _ => (1 : ZMod 2),
        Submodule.subset_span (Or.inl hf)⟩ : ↥Aprime) =
        ⟨fun _ => (1 : ZMod 2), Submodule.subset_span (Or.inl hf)⟩}
      have huniv : {k | rhoAprime k (⟨fun _ => (1 : ZMod 2),
          Submodule.subset_span (Or.inl hf)⟩ : ↥Aprime) =
          ⟨fun _ => (1 : ZMod 2), Submodule.subset_span (Or.inl hf)⟩} = Set.univ :=
        Set.eq_univ_of_forall (fun k => by
          apply Subtype.ext
          funext t
          rfl)
      rw [huniv]
      exact isOpen_univ
    · obtain ⟨s, rfl⟩ := hf
      show IsOpen {k | rhoAprime k (⟨⇑(evalS s),
        Submodule.subset_span (Or.inr ⟨s, rfl⟩)⟩ : ↥Aprime) =
        ⟨⇑(evalS s), Submodule.subset_span (Or.inr ⟨s, rfl⟩)⟩}
      have hset : {k | rhoAprime k (⟨⇑(evalS s),
          Submodule.subset_span (Or.inr ⟨s, rfl⟩)⟩ : ↥Aprime) =
          ⟨⇑(evalS s), Submodule.subset_span (Or.inr ⟨s, rfl⟩)⟩} =
          (⇑(evalS s)) ⁻¹' {0} := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hk
          have h0 := congrFun (congrArg Subtype.val hk) 0
          simpa [rhoAprime_val] using h0
        · intro hk
          apply Subtype.ext
          funext t
          simp [rhoAprime_val, map_add, hk]
      rw [hset]
      exact (isOpen_discrete _).preimage (continuous_evalS s)
  | zero =>
    show IsOpen {k | rhoAprime k (⟨0, Aprime.zero_mem⟩ : ↥Aprime) =
      ⟨0, Aprime.zero_mem⟩}
    have huniv : {k | rhoAprime k (⟨0, Aprime.zero_mem⟩ : ↥Aprime) =
        ⟨0, Aprime.zero_mem⟩} = Set.univ :=
      Set.eq_univ_of_forall (fun k => by
        apply Subtype.ext
        funext t
        simp [rhoAprime_val])
    rw [huniv]
    exact isOpen_univ
  | add f g hf hg ihf ihg =>
    show IsOpen {k | rhoAprime k (⟨f, hf⟩ + ⟨g, hg⟩) = ⟨f, hf⟩ + ⟨g, hg⟩}
    show IsOpen (stabA (⟨f, hf⟩ + ⟨g, hg⟩) : Set Khat)
    refine isOpen_of_subgroup_le (H := stabA ⟨f, hf⟩ ⊓ stabA ⟨g, hg⟩) ?_ ?_
    · intro k hk
      obtain ⟨hkf, hkg⟩ := AddSubgroup.mem_inf.mp hk
      have hkf' : rhoAprime k ⟨f, hf⟩ = ⟨f, hf⟩ := hkf
      have hkg' : rhoAprime k ⟨g, hg⟩ = ⟨g, hg⟩ := hkg
      show rhoAprime k (⟨f, hf⟩ + ⟨g, hg⟩) = ⟨f, hf⟩ + ⟨g, hg⟩
      rw [rhoAprime_add, hkf', hkg']
    · rw [AddSubgroup.coe_inf]
      exact ihf.inter ihg
  | smul a f hf ih =>
    show IsOpen {k | rhoAprime k (a • ⟨f, hf⟩) = a • ⟨f, hf⟩}
    show IsOpen (stabA (a • ⟨f, hf⟩) : Set Khat)
    refine isOpen_of_subgroup_le (H := stabA ⟨f, hf⟩) ?_ ?_
    · intro k hk
      have hk' : rhoAprime k ⟨f, hf⟩ = ⟨f, hf⟩ := hk
      show rhoAprime k (a • ⟨f, hf⟩) = a • ⟨f, hf⟩
      rw [rhoAprime_smul, hk']
    · exact ih

lemma phiOf_eq_of_additive {φ : V → ZMod 2} (hφ : ∀ x y, φ (x + y) = φ x + φ y)
    (x : V) : phiOf (fun i => φ (eb i)) x = φ x := by
  have hφ0 : φ 0 = 0 := by
    have h := hφ 0 0
    simp only [add_zero, zero_add] at h
    rw [z2_add_self] at h
    exact h
  induction x using Finsupp.induction with
  | zero => simp [phiOf_apply, hφ0]
  | single_add a b f ha hb ih =>
    have hb1 : b = 1 := z2_eq_one hb
    subst hb1
    rw [map_add, hφ, ih]
    congr 1
    rw [phiOf_apply, Finsupp.sum_single_index (by simp)]
    simp [eb]

lemma killed_one (φ : V → ZMod 2) (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
    ∃ f : ↥Aprime, ∀ x, rhoAprime (iota x) f = f + iA (φ x) := by
  refine ⟨⟨⇑(evalS (fun i => φ (eb i))), Submodule.subset_span (by simp)⟩, fun x => ?_⟩
  apply Subtype.ext
  funext t
  show evalS (fun i => φ (eb i)) (t + iota x) =
    evalS (fun i => φ (eb i)) t + φ x
  rw [map_add, evalS_iota, phiOf_eq_of_additive hφ]

lemma mix2_two (a : ZMod 2) : a * 2 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 2 = 0 := by decide
  exact hdec a

lemma mix2_three (a : ZMod 2) : a * 3 = a := by
  have hdec : ∀ b : ZMod 2, b * 3 = b := by decide
  exact hdec a

lemma mix2_four (a : ZMod 2) : a * 4 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 4 = 0 := by decide
  exact hdec a

lemma mix2_five (a : ZMod 2) : a * 5 = a := by
  have hdec : ∀ b : ZMod 2, b * 5 = b := by decide
  exact hdec a

lemma mix2_six (a : ZMod 2) : a * 6 = 0 := by
  have hdec : ∀ b : ZMod 2, b * 6 = 0 := by decide
  exact hdec a

lemma z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by simp [z2_add_self]
    _ = (a + b) + b := by abel
    _ = b := by rw [h]; simp

lemma eq_sum_single {F : V → ZMod 2} (h0 : F 0 = 0)
    (hadd : ∀ a b, F (a + b) = F a + F b) (x : V) :
    F x = ∑ j ∈ x.support, F (eb j) := by
  induction x using Finsupp.induction with
  | zero => simp [h0]
  | single_add a b f ha hb ih =>
    have hb1 : b = 1 := z2_eq_one hb
    subst hb1
    have hsupp : (Finsupp.single a (1 : ZMod 2) + f).support = insert a f.support := by
      rw [Finsupp.support_add_eq]
      · simp [Finsupp.support_single_ne_zero]
      · simp [Finsupp.support_single_ne_zero, ha]
    rw [hadd, ih, hsupp, Finset.sum_insert ha]
    simp only [eb]

lemma skew_aux : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ZMod 2,
    a2 + a1 + a9 + a7 = 0 → a7 + a8 + a3 + a4 = 0 → a5 + a8 + a9 + a6 = 0 →
    a1 + a3 = (a6 + a4) + (a2 + a5) := by decide

noncomputable def Skew (c : V → V → ZMod 2) (x y : V) : ZMod 2 :=
  c x y + c y x

lemma skew_comm (c : V → V → ZMod 2) (x y : V) : Skew c x y = Skew c y x := by
  simp [Skew, add_comm]

lemma skew_add_left {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x1 x2 y : V) : Skew c (x1 + x2) y = Skew c x1 y + Skew c x2 y := by
  have h1 := hc x1 x2 y
  have h2 := hc y x1 x2
  have h3 := hc x1 y x2
  dsimp only at h1 h2 h3
  rw [add_comm y x1] at h2
  rw [add_comm y x2] at h3
  simp only [z2_sub] at h1 h2 h3
  simp only [Skew]
  exact skew_aux _ _ _ _ _ _ _ _ _ h1 h2 h3

lemma skew_add_right {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x y1 y2 : V) : Skew c x (y1 + y2) = Skew c x y1 + Skew c x y2 := by
  rw [skew_comm c x (y1 + y2), skew_add_left hc y1 y2 x, skew_comm c y1 x,
    skew_comm c y2 x]

lemma skew_zero_left {c : V → V → ZMod 2} (hc0L : ∀ y, c 0 y = 0)
    (hc0R : ∀ x, c x 0 = 0) (y : V) : Skew c 0 y = 0 := by
  simp [Skew, hc0L, hc0R]

lemma cocycle_apply_zero_right {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (x : V) : c x 0 = c 0 0 := by
  have h := hc x 0 0
  dsimp only at h
  simp only [add_zero, zero_add, z2_sub] at h
  have hdec : ∀ a b : ZMod 2, ((a + b) + b) + b = 0 → b = a := by decide
  exact hdec _ _ h

lemma cocycle_apply_zero_left {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (y : V) : c 0 y = c 0 0 := by
  have h := hc 0 0 y
  dsimp only at h
  simp only [add_zero, zero_add, z2_sub] at h
  have hdec : ∀ a b : ZMod 2, ((a + a) + a) + b = 0 → a = b := by decide
  exact hdec _ _ h

lemma exists_normalized (c : V → V → ZMod 2) (hc : Cocycle2 (fun _ a => a) c) :
    ∃ c1 : V → V → ZMod 2, Cocycle2 (fun _ a => a) c1 ∧
      (∀ x, c1 x 0 = 0) ∧ (∀ y, c1 0 y = 0) ∧ ∀ x y, c x y = c1 x y + c 0 0 := by
  refine ⟨fun x y => c x y + c 0 0, ?_, ?_, ?_, ?_⟩
  · intro x y z
    have h := hc x y z
    dsimp only at h ⊢
    simp only [z2_sub] at h ⊢
    ring_nf at h ⊢
    simp only [mix2_four, add_zero] at ⊢
    exact h
  · intro x
    show c x 0 + c 0 0 = 0
    rw [cocycle_apply_zero_right hc]
    exact z2_add_self _
  · intro y
    show c 0 y + c 0 0 = 0
    rw [cocycle_apply_zero_left hc]
    exact z2_add_self _
  · intro x y
    show c x y = (c x y + c 0 0) + c 0 0
    rw [add_assoc, z2_add_self, add_zero]

noncomputable def Beta (c : V → V → ZMod 2) (i j : ℕ) : ZMod 2 :=
  if i < j then Skew c (eb i) (eb j) else if i = j then c (eb i) (eb i) else 0

noncomputable def Bhat (c : V → V → ZMod 2) (x y : V) : ZMod 2 :=
  Finsupp.sum x fun i xi => Finsupp.sum y fun j yj => xi * yj * Beta c i j

lemma Bhat_add_left (c : V → V → ZMod 2) (x1 x2 y : V) :
    Bhat c (x1 + x2) y = Bhat c x1 y + Bhat c x2 y := by
  unfold Bhat
  exact Finsupp.sum_add_index (fun i _ => by simp) (fun i _ a b => by
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring)

lemma Bhat_add_right (c : V → V → ZMod 2) (x y1 y2 : V) :
    Bhat c x (y1 + y2) = Bhat c x y1 + Bhat c x y2 := by
  have step : ∀ i xi,
      (Finsupp.sum (y1 + y2) fun j yj => xi * yj * Beta c i j) =
        (Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
          (Finsupp.sum y2 fun j yj => xi * yj * Beta c i j) :=
    fun i xi => Finsupp.sum_add_index (fun j _ => by simp) (fun j _ a b => by ring)
  unfold Bhat
  calc Finsupp.sum x (fun i xi => Finsupp.sum (y1 + y2) fun j yj => xi * yj * Beta c i j)
      = Finsupp.sum x (fun i xi =>
          (Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
            (Finsupp.sum y2 fun j yj => xi * yj * Beta c i j)) := by
        congr 1
        funext i xi
        exact step i xi
    _ = (Finsupp.sum x fun i xi => Finsupp.sum y1 fun j yj => xi * yj * Beta c i j) +
          (Finsupp.sum x fun i xi => Finsupp.sum y2 fun j yj => xi * yj * Beta c i j) := by
        simp only [Finsupp.sum]
        rw [Finset.sum_add_distrib]

lemma Bhat_zero_left (c : V → V → ZMod 2) (y : V) : Bhat c 0 y = 0 := by
  simp [Bhat]

lemma Bhat_zero_right (c : V → V → ZMod 2) (x : V) : Bhat c x 0 = 0 := by
  simp [Bhat]

lemma Bhat_single_single (c : V → V → ZMod 2) (i j : ℕ) :
    Bhat c (eb i) (eb j) = Beta c i j := by
  simp [Bhat, eb]

lemma Bhat_eb_left_eq_zero {c : V → V → ZMod 2} {i : ℕ} {y : V}
    (hy : ∀ j ∈ y.support, j < i) : Bhat c (eb i) y = 0 := by
  rw [eq_sum_single (F := fun t => Bhat c (eb i) t) (Bhat_zero_right c (eb i)) (fun a b => Bhat_add_right c (eb i) a b) y]
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := hy j hj
  rw [Bhat_single_single]
  simp [Beta, show ¬ i < j by omega, show i ≠ j by omega]

lemma Bhat_right_eb_eq_skew {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) {x : V} {i : ℕ}
    (hx : ∀ j ∈ x.support, j < i) : Bhat c x (eb i) = Skew c x (eb i) := by
  rw [eq_sum_single (F := fun t => Bhat c t (eb i)) (Bhat_zero_left c (eb i)) (fun a b => Bhat_add_left c a b (eb i)) x,
    eq_sum_single (F := fun t => Skew c t (eb i)) (skew_zero_left hc0L hc0R (eb i)) (fun a b => skew_add_left hc a b (eb i)) x]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Bhat_single_single]
  simp [Beta, hx j hj]

noncomputable def bOf (c : V → V → ZMod 2) (x : V) : ZMod 2 :=
  ∑ j ∈ x.support, c (eb j) (x.filter (· < j))

lemma support_add_eb_eq_erase {x : V} {i : ℕ} (hi : i ∈ x.support) :
    (x + eb i).support = x.support.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [Finsupp.mem_support_iff, Finsupp.add_apply, eb,
      coeff_eq_one_of_mem hi, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [Finsupp.mem_support_iff, Finsupp.add_apply, eb, Finsupp.single_apply, hj,
      Ne.symm hj, Finset.mem_erase]

lemma filter_lt_eq_add_eb {x : V} {i : ℕ} (hi : i ∈ x.support)
    (hmax : ∀ j ∈ x.support, j ≤ i) : x.filter (· < i) = x + eb i := by
  ext k
  simp only [Finsupp.filter_apply, Finsupp.add_apply]
  by_cases hk : k < i
  · have hik : i ≠ k := Ne.symm (ne_of_lt hk)
    simp [hk, eb, Finsupp.single_apply, hik]
  · by_cases hki : k = i
    · subst hki
      simp [hk, eb, coeff_eq_one_of_mem hi, show (1 : ZMod 2) + 1 = 0 by decide]
    · have hxk : x k = 0 := by
        by_contra hne
        have hk2 : k ∈ x.support := Finsupp.mem_support_iff.mpr hne
        have hle := hmax k hk2
        omega
      simp [hk, eb, Finsupp.single_apply, hki, Ne.symm hki, hxk]

lemma filter_lt_add_eb_of_lt {x : V} {i j : ℕ} (hj : j ∈ (x + eb i).support)
    (hji : j < i) : (x + eb i).filter (· < j) = x.filter (· < j) := by
  ext k
  simp only [Finsupp.filter_apply, Finsupp.add_apply]
  by_cases hk : k < j
  · have hik : i ≠ k := by omega
    simp [hk, eb, Finsupp.single_apply, hik]
  · simp [hk]

lemma bOf_peel {c : V → V → ZMod 2} {x : V} {i : ℕ} (hi : i ∈ x.support)
    (hmax : ∀ j ∈ x.support, j ≤ i) :
    bOf c x = bOf c (x + eb i) + c (eb i) (x + eb i) := by
  have hterm : ∀ j ∈ (x + eb i).support,
      c (eb j) (x.filter (· < j)) = c (eb j) ((x + eb i).filter (· < j)) := by
    intro j hj
    have hj2 : j ∈ (x + eb i).support := hj
    rw [support_add_eb_eq_erase hi] at hj
    have hjsupp : j ∈ x.support := (Finset.mem_erase.mp hj).2
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hji : j < i := by
      have hle := hmax j hjsupp
      omega
    rw [filter_lt_add_eb_of_lt hj2 hji]
  unfold bOf
  rw [← Finset.add_sum_erase _ _ hi, filter_lt_eq_add_eb hi hmax,
    support_add_eb_eq_erase hi, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hterm j (by rw [support_add_eb_eq_erase hi]; exact hj)

lemma bOf_zero (c : V → V → ZMod 2) : bOf c 0 = 0 := by
  simp [bOf]

lemma D_eq_zero {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) :
    ∀ n x y, x.support.card + y.support.card = n →
      c x y + (bOf c y - bOf c (x + y) + bOf c x) + Bhat c x y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    by_cases hx0 : x = 0
    · subst hx0
      simp [hc0L, bOf_zero, Bhat_zero_left, z2_add_self]
    by_cases hy0 : y = 0
    · subst hy0
      simp [hc0R, bOf_zero, Bhat_zero_right, z2_add_self]
    have hsuppne : (x.support ∪ y.support).Nonempty := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hx0
      exact ⟨j, Finset.mem_union_left _ hj⟩
    obtain ⟨i, hi_union, hi_max⟩ :
        ∃ i, i ∈ x.support ∪ y.support ∧ ∀ j ∈ x.support ∪ y.support, j ≤ i :=
      ⟨(x.support ∪ y.support).max' hsuppne, Finset.max'_mem _ _, fun j hj => Finset.le_max' _ _ hj⟩
    have hmaxx : ∀ j ∈ x.support, j ≤ i :=
      fun j hj => hi_max j (Finset.mem_union_left _ hj)
    have hmaxy : ∀ j ∈ y.support, j ≤ i :=
      fun j hj => hi_max j (Finset.mem_union_right _ hj)
    by_cases hix : i ∈ x.support <;> by_cases hiy : i ∈ y.support
    · -- Case C: i in both supports
      set x' := x + eb i with hx'def
      set y' := y + eb i with hy'def
      have hxsplit : eb i + x' = x := by
        rw [hx'def]
        calc eb i + (x + eb i) = x + (eb i + eb i) := by abel
          _ = x := by rw [eb_add_self, add_zero]
      have hysplit : eb i + y' = y := by
        rw [hy'def]
        calc eb i + (y + eb i) = y + (eb i + eb i) := by abel
          _ = y := by rw [eb_add_self, add_zero]
      have hcardx' : x'.support.card = x.support.card - 1 := by
        rw [hx'def, support_add_eb_eq_erase hix, Finset.card_erase_of_mem hix]
      have hcardpos : 0 < x.support.card := Finset.card_pos.mpr ⟨i, hix⟩
      have ih' := ih (x'.support.card + y.support.card) (by omega) x' y rfl
      have pbx : bOf c x = bOf c x' + c (eb i) x' := bOf_peel hix hmaxx
      have pby : bOf c y = bOf c y' + c (eb i) y' := bOf_peel hiy hmaxy
      have hxy : x + y = x' + y' := by
        rw [← hxsplit, ← hysplit]
        calc (eb i + x') + (eb i + y') = (eb i + eb i) + (x' + y') := by abel
          _ = x' + y' := by rw [eb_add_self, zero_add]
      have pbxy : bOf c (x + y) = bOf c (x' + y') := by rw [hxy]
      have Bey0 : Bhat c (eb i) y' = 0 := by
        apply Bhat_eb_left_eq_zero
        intro j hj
        have hjy : j ∈ y.support := by
          rw [hy'def, support_add_eb_eq_erase hiy] at hj
          exact (Finset.mem_erase.mp hj).2
        have hle := hmaxy j hjy
        have hne : j ≠ i := by
          rw [hy'def, support_add_eb_eq_erase hiy] at hj
          exact (Finset.mem_erase.mp hj).1
        omega
      have hBhatsplit : Bhat c x y =
          (c (eb i) (eb i) + Bhat c (eb i) y') + Bhat c x' (eb i) + Bhat c x' y' := by
        have hBeta_i : Beta c i i = c (eb i) (eb i) := by simp [Beta]
        calc Bhat c x y = Bhat c (eb i + x') (eb i + y') := by rw [hxsplit, hysplit]
          _ = (Bhat c (eb i) (eb i) + Bhat c (eb i) y') +
              (Bhat c x' (eb i) + Bhat c x' y') := by
              rw [Bhat_add_left c (eb i) x' (eb i + y'), Bhat_add_right c (eb i) (eb i) y',
                Bhat_add_right c x' (eb i) y']
          _ = (c (eb i) (eb i) + Bhat c (eb i) y') + Bhat c x' (eb i) + Bhat c x' y' := by
              rw [Bhat_single_single, hBeta_i]; abel
      have harg : x' + y = eb i + (x' + y') := by
        rw [← hysplit]; abel
      have d1 := hc (eb i) x' y
      dsimp only at d1
      rw [hxsplit, harg] at d1
      have d2 := hc (eb i) (eb i) (x' + y')
      dsimp only at d2
      rw [eb_add_self, hc0L] at d2
      have hix'y : i ∈ (x' + y).support := by
        rw [Finsupp.mem_support_iff]
        have hx'i0 : x' i = 0 := by
          rw [hx'def]
          simp [Finsupp.add_apply, eb, coeff_eq_one_of_mem hix,
            show (1 : ZMod 2) + 1 = 0 by decide]
        simp [Finsupp.add_apply, hx'i0, coeff_eq_one_of_mem hiy]
      have hmaxx'y : ∀ j ∈ (x' + y).support, j ≤ i := by
        intro j hj
        have hj2 := Finsupp.support_add hj
        rcases Finset.mem_union.mp hj2 with hjx | hjy
        · have hjx2 : j ∈ x.support := by
            rw [hx'def, support_add_eb_eq_erase hix] at hjx
            exact (Finset.mem_erase.mp hjx).2
          exact hmaxx j hjx2
        · exact hmaxy j hjy
      have pbx'y : bOf c (x' + y) = bOf c (x' + y') + c (eb i) (x' + y') := by
        have h := bOf_peel (c := c) (x := x' + y) (i := i) hix'y hmaxx'y
        have heq : x' + y + eb i = x' + y' := by rw [hy'def]; abel
        rwa [heq] at h
      have heq4 : Bhat c x' y = Bhat c x' (eb i) + Bhat c x' y' := by
        rw [← hysplit]
        exact Bhat_add_right c x' (eb i) y'
      simp only [z2_sub] at ih' d1 d2 ⊢
      rw [pbx, pby, pbxy, hBhatsplit, Bey0]
      have hgoal : (c x y + (((bOf c y' + c (eb i) y') + bOf c (x' + y')) +
            (bOf c x' + c (eb i) x'))) +
          ((c (eb i) (eb i) + 0) + Bhat c x' (eb i) + Bhat c x' y') =
          (c x' y + (bOf c y + bOf c (x' + y) + bOf c x') + Bhat c x' y) +
          ((c x' y + c x y) + c (eb i) (eb i + (x' + y')) + c (eb i) x') +
          ((c (eb i) (x' + y') + 0) + c (eb i) (eb i + (x' + y')) + c (eb i) (eb i)) +
          (Bhat c x' y + Bhat c x' (eb i) + Bhat c x' y') +
          (bOf c (x' + y) + bOf c (x' + y') + c (eb i) (x' + y')) +
          (bOf c y + bOf c y' + c (eb i) y') +
          (-(c x' y + bOf c y + bOf c (x' + y) + Bhat c x' y +
            c (eb i) (eb i + (x' + y')) + c (eb i) (x' + y')) +
            -(c x' y + bOf c y + bOf c (x' + y) + Bhat c x' y +
            c (eb i) (eb i + (x' + y')) + c (eb i) (x' + y'))) := by abel
      rw [hgoal, ih', d1, d2, heq4, pbx'y, pby]
      ring_nf
      simp [mul_two, z2_add_self, mix2_two, mix2_three, mix2_four, mix2_five, mix2_six,
        z2_neg, neg_mul]
    · -- Case A: i in x only
      set x' := x + eb i with hx'def
      have hxsplit : eb i + x' = x := by
        rw [hx'def]
        calc eb i + (x + eb i) = x + (eb i + eb i) := by abel
          _ = x := by rw [eb_add_self, add_zero]
      have hcardx' : x'.support.card = x.support.card - 1 := by
        rw [hx'def, support_add_eb_eq_erase hix, Finset.card_erase_of_mem hix]
      have hcardpos : 0 < x.support.card := Finset.card_pos.mpr ⟨i, hix⟩
      have ih' := ih (x'.support.card + y.support.card) (by omega) x' y rfl
      have pbx : bOf c x = bOf c x' + c (eb i) x' := bOf_peel hix hmaxx
      have hixy : i ∈ (x + y).support := by
        rw [Finsupp.mem_support_iff]
        simp [Finsupp.add_apply, coeff_eq_one_of_mem hix,
          Finsupp.notMem_support_iff.mp hiy]
      have hxy_max : ∀ j ∈ (x + y).support, j ≤ i := by
        intro j hj
        exact hi_max j (Finsupp.support_add hj)
      have pbxy : bOf c (x + y) = bOf c (x' + y) + c (eb i) (x' + y) := by
        have h := bOf_peel (c := c) (x := x + y) (i := i) hixy hxy_max
        have heq : x + y + eb i = x' + y := by rw [hx'def]; abel
        rwa [heq] at h
      have hBey : Bhat c (eb i) y = 0 := by
        apply Bhat_eb_left_eq_zero
        intro j hj
        have hle := hmaxy j hj
        have hne : j ≠ i := by
          rintro rfl
          exact hiy hj
        omega
      have hBhat : Bhat c x y = Bhat c x' y := by
        calc Bhat c x y = Bhat c (eb i + x') y := by rw [hxsplit]
          _ = Bhat c (eb i) y + Bhat c x' y := Bhat_add_left c _ _ _
          _ = Bhat c x' y := by rw [hBey, zero_add]
      have d1 := hc (eb i) x' y
      dsimp only at d1
      rw [hxsplit] at d1
      simp only [z2_sub] at d1 ih' ⊢
      rw [pbx, pbxy, hBhat]
      have hgoal : (c x y + ((bOf c y + (bOf c (x' + y) + c (eb i) (x' + y))) +
            (bOf c x' + c (eb i) x')) + Bhat c x' y) =
          (c x' y + (bOf c y + bOf c (x' + y) + bOf c x') + Bhat c x' y) +
          ((c x' y + c x y) + c (eb i) (x' + y) + c (eb i) x') +
          (-(c x' y) + -(c x' y)) := by abel
      rw [hgoal, ih', d1]
      simp [← neg_add, z2_add_self]
    · -- Case B: i in y only
      set y' := y + eb i with hy'def
      have hysplit : eb i + y' = y := by
        rw [hy'def]
        calc eb i + (y + eb i) = y + (eb i + eb i) := by abel
          _ = y := by rw [eb_add_self, add_zero]
      have hcardy' : y'.support.card = y.support.card - 1 := by
        rw [hy'def, support_add_eb_eq_erase hiy, Finset.card_erase_of_mem hiy]
      have hcardpos : 0 < y.support.card := Finset.card_pos.mpr ⟨i, hiy⟩
      have ih' := ih (x.support.card + y'.support.card) (by omega) x y' rfl
      have pby : bOf c y = bOf c y' + c (eb i) y' := bOf_peel hiy hmaxy
      have hixy : i ∈ (x + y).support := by
        rw [Finsupp.mem_support_iff]
        simp [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hix,
          coeff_eq_one_of_mem hiy]
      have hxy_max : ∀ j ∈ (x + y).support, j ≤ i := by
        intro j hj
        exact hi_max j (Finsupp.support_add hj)
      have pbxy : bOf c (x + y) = bOf c (x + y') + c (eb i) (x + y') := by
        have h := bOf_peel (c := c) (x := x + y) (i := i) hixy hxy_max
        have heq : x + y + eb i = x + y' := by rw [hy'def]; abel
        rwa [heq] at h
      have hBhatsplit : Bhat c x y = Bhat c x (eb i) + Bhat c x y' := by
        rw [← hysplit]
        exact Bhat_add_right c x (eb i) y'
      have hskew : Bhat c x (eb i) = Skew c x (eb i) := by
        apply Bhat_right_eb_eq_skew hc hc0L hc0R
        intro j hj
        have hle := hmaxx j hj
        have hne : j ≠ i := by
          rintro rfl
          exact hix hj
        omega
      have hSadd : Skew c (x + y') (eb i) = Skew c x (eb i) + Skew c y' (eb i) :=
        skew_add_left hc x y' (eb i)
      simp only [Skew] at hSadd hskew
      have hy'add : y' + eb i = y := by
        rw [add_comm]
        exact hysplit
      have d1 := hc x y' (eb i)
      dsimp only at d1
      rw [hy'add] at d1
      simp only [z2_sub] at d1 ih' ⊢
      rw [pby, pbxy, hBhatsplit]
      have hgoal : (c x y + (((bOf c y' + c (eb i) y') + (bOf c (x + y') + c (eb i) (x + y'))) +
            bOf c x)) + (Bhat c x (eb i) + Bhat c x y') =
          (c x y' + (bOf c y' + bOf c (x + y') + bOf c x) + Bhat c x y') +
          ((c y' (eb i) + c (x + y') (eb i)) + c x y + c x y') +
          ((c (x + y') (eb i) + c (eb i) (x + y')) +
            ((c x (eb i) + c (eb i) x) + (c y' (eb i) + c (eb i) y'))) +
          (Bhat c x (eb i) + (c x (eb i) + c (eb i) x)) +
          (-(c x y' + c y' (eb i) + c (x + y') (eb i) + c x (eb i) + c (eb i) x) +
            -(c x y' + c y' (eb i) + c (x + y') (eb i) + c x (eb i) + c (eb i) x)) := by abel
      rw [hgoal, ih', d1, hSadd, hskew]
      ring_nf
      simp [mul_two, z2_add_self, mix2_two, mix2_three, mix2_four, mix2_five, mix2_six,
        z2_neg, neg_mul]
    · exfalso
      rcases Finset.mem_union.mp hi_union with h | h <;> contradiction

lemma bilinear_rep {c : V → V → ZMod 2} (hc : Cocycle2 (fun _ a => a) c)
    (hc0L : ∀ y, c 0 y = 0) (hc0R : ∀ x, c x 0 = 0) (x y : V) :
    c x y = Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x) := by
  have hD := D_eq_zero hc hc0L hc0R (x.support.card + y.support.card) x y rfl
  calc c x y = c x y + (Bhat c x y + Bhat c x y) +
        ((bOf c y - bOf c (x + y) + bOf c x) + (bOf c y - bOf c (x + y) + bOf c x)) := by
        simp [z2_add_self]
    _ = (c x y + (bOf c y - bOf c (x + y) + bOf c x) + Bhat c x y) +
        (Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x)) := by abel
    _ = Bhat c x y + (bOf c y - bOf c (x + y) + bOf c x) := by rw [hD]; simp

lemma killed_of_bilinear {B : V → V → ZMod 2}
    (hBaddL : ∀ x1 x2 y, B (x1 + x2) y = B x1 y + B x2 y)
    (hBaddR : ∀ x y1 y2, B x (y1 + y2) = B x y1 + B x y2)
    {b0 : V → ZMod 2} {c : V → V → ZMod 2}
    (hrel : ∀ x y, c x y = B x y + (b0 y - b0 (x + y) + b0 x)) :
    Coboundary2 (fun x f => rhoAprime (iota x) f) (fun x y => iA (c x y)) := by
  have hB0L : ∀ y, B 0 y = 0 := by
    intro y
    have h := hBaddL 0 0 y
    simp only [zero_add] at h
    rwa [z2_add_self] at h
  have heval : ∀ x y, evalS (fun j => B (eb j) y) (iota x) = B x y := by
    intro x y
    rw [evalS_iota, phiOf_apply]
    simp only [Finsupp.sum]
    rw [eq_sum_single (F := fun t => B t y) (hB0L y) (fun a b => hBaddL a b y) x]
    apply Finset.sum_congr rfl
    intro j hj
    rw [coeff_eq_one_of_mem hj, one_mul]
  have htxy : ∀ x y, (fun j => B (eb j) (x + y)) =
      (fun j => B (eb j) x) + (fun j => B (eb j) y) := by
    intro x y
    funext j
    simp [Pi.add_apply, hBaddR]
  refine ⟨fun x => ⟨⇑(evalS (fun j => B (eb j) x)),
    Submodule.subset_span (by simp)⟩ + iA (b0 x), ?_⟩
  intro x y
  dsimp only
  apply Subtype.ext
  funext k
  simp only [Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply,
    rhoAprime_val, iA_val]
  rw [hrel x y, map_add, heval x y, htxy x y, evalS_add_apply]
  ring

lemma killed_two (c : V → V → ZMod 2) (hc : Cocycle2 (fun _ a => a) c) :
    Coboundary2 (fun x f => rhoAprime (iota x) f) (fun x y => iA (c x y)) := by
  obtain ⟨c1, hc1, hc1R, hc1L, hrel0⟩ := exists_normalized c hc
  have hrep : ∀ x y, c1 x y =
      Bhat c1 x y + (bOf c1 y - bOf c1 (x + y) + bOf c1 x) :=
    fun x y => bilinear_rep hc1 hc1L hc1R x y
  have hkill1 := killed_of_bilinear (B := Bhat c1) (b0 := bOf c1) (c := c1)
    (fun x1 x2 y => Bhat_add_left c1 x1 x2 y) (fun x y1 y2 => Bhat_add_right c1 x y1 y2) hrep
  obtain ⟨b1, hb1⟩ := hkill1
  refine ⟨fun x => b1 x + iA (c 0 0), ?_⟩
  intro x y
  dsimp only
  rw [rhoAprime_add, rhoAprime_iA]
  have h1 := hb1 x y
  dsimp only at h1
  symm
  calc rhoAprime (iota x) (b1 y) + iA (c 0 0) - (b1 (x + y) + iA (c 0 0)) +
        (b1 x + iA (c 0 0))
      = (rhoAprime (iota x) (b1 y) - b1 (x + y) + b1 x) + iA (c 0 0) := by abel
    _ = iA (c1 x y) + iA (c 0 0) := by rw [← h1]
    _ = iA (c x y) := by
        rw [← map_add]
        congr 1
        exact (hrel0 x y).symm

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_161149.main := by
  refine ⟨dense_iota, Aprime_continuous, c0_cocycle, ?_, ?_, ?_, ?_⟩
  · intro B _ _ ρ hρ i hi heq
    exact no_finite_replacement B ρ hρ i hi heq
  · intro z hz hz2
    exact c0_not_in_image z hz hz2
  · intro φ hφ
    exact killed_one φ hφ
  · intro c hc
    exact killed_two c hc
