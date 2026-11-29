import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

namespace OMABez

noncomputable abbrev V (k : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  restrictTotalDegree (Fin 2) ℝ k

def idx (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1)).biUnion (fun s => (Finset.range (s + 1)).image (fun i => (i, s - i)))

theorem memV (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) : p ∈ V k ↔ p.totalDegree ≤ k :=
  mem_restrictTotalDegree _ _ _

theorem two_mul_card_idx (k : ℕ) : 2 * (idx k).card = (k + 1) * (k + 2) := by
  have h : (idx k).card = ∑ s ∈ Finset.range (k + 1), (s + 1) := by
    rw [idx, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro i j hij
      exact (Prod.mk.inj hij).1
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr (fun p ha hb => hab ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hb
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [Finset.mem_range] at hi hj
      omega
  rw [h]
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem finrank_V (k : ℕ) : Module.finrank ℝ (V k) = (idx k).card := by
  unfold V restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)) (fun n => ?_))
  have h : (n.sum fun _ e => e) = n 0 + n 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  show (n.sum fun _ e => e) ≤ k ↔ (n 0, n 1) ∈ idx k
  rw [h]
  constructor
  · intro hk
    refine Finset.mem_biUnion.mpr ⟨n 0 + n 1, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨n 0, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Prod.ext rfl (by omega)
  · intro hm
    obtain ⟨s, hs, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [Finset.mem_range] at hs hi
    omega

theorem bez (F G : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hdvd : ¬ F ∣ G)
    (Z : Finset (Fin 2 → ℝ)) (hZ : ∀ z ∈ Z, eval z F = 0 ∧ eval z G = 0) :
    Z.card ≤ F.totalDegree * G.totalDegree := by
  obtain ⟨a, ha⟩ : ∃ a, a = F.totalDegree := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = G.totalDegree := ⟨_, rfl⟩
  rw [← ha, ← hb]
  obtain ⟨n, hn⟩ : ∃ n, n = Z.card := ⟨_, rfl⟩
  rw [← hn]
  let ev : V (n + a + b) →ₗ[ℝ] (Z → ℝ) :=
    LinearMap.pi (fun z : Z => (aeval (z : Fin 2 → ℝ)).toLinearMap.comp (V (n + a + b)).subtype)
  have ev_apply : ∀ (p : V (n + a + b)) (z : Z),
      ev p z = eval (z : Fin 2 → ℝ) (p : MvPolynomial (Fin 2) ℝ) := fun p z => rfl
  have hsurj : Function.Surjective ev := by
    intro f
    have key : ∀ z : Z, ∃ L : MvPolynomial (Fin 2) ℝ, L.totalDegree ≤ n ∧
        eval (z : Fin 2 → ℝ) L ≠ 0 ∧ ∀ w : Z, w ≠ z → eval (w : Fin 2 → ℝ) L = 0 := by
      intro z
      have hco : ∀ w : Fin 2 → ℝ, ∃ i : Fin 2, w ≠ (z : Fin 2 → ℝ) →
          w i ≠ (z : Fin 2 → ℝ) i := by
        intro w
        by_cases h : w = z
        · exact ⟨0, fun h' => absurd h h'⟩
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact ⟨i, fun _ => hi⟩
      choose c hc using hco
      refine ⟨∏ w ∈ Z.erase (z : Fin 2 → ℝ), (X (c w) - C (w (c w))), ?_, ?_, ?_⟩
      · refine (totalDegree_finsetProd _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 (fun w _ => ?_)).trans ?_
        · exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
        · rw [smul_eq_mul, mul_one, hn]
          exact Finset.card_erase_le
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr (fun w hw => ?_)
        rw [map_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Ne.symm (hc w (Finset.ne_of_mem_erase hw)))
      · intro w hw
        rw [map_prod]
        have hmem : (w : Fin 2 → ℝ) ∈ Z.erase (z : Fin 2 → ℝ) :=
          Finset.mem_erase.mpr ⟨fun h => hw (Subtype.ext h), w.2⟩
        refine Finset.prod_eq_zero hmem ?_
        rw [map_sub, eval_X, eval_C, sub_self]
    choose L hLd hL1 hL0 using key
    have hmem : ∀ z : Z, L z ∈ V (n + a + b) := fun z =>
      (memV _ _).mpr ((hLd z).trans (by omega))
    refine ⟨∑ z : Z, (f z / eval (z : Fin 2 → ℝ) (L z)) •
      (⟨L z, hmem z⟩ : V (n + a + b)), ?_⟩
    funext w
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
    · rw [map_smul, Pi.smul_apply]
      exact div_mul_cancel₀ (f w) (hL1 w)
    · intro z _ hz
      rw [map_smul, Pi.smul_apply]
      show (f z / eval (z : Fin 2 → ℝ) (L z)) * eval (w : Fin 2 → ℝ) (L z) = 0
      rw [hL0 z w (Ne.symm hz), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ w) h
  have mulmem : ∀ (Q : MvPolynomial (Fin 2) ℝ) (k m : ℕ), Q.totalDegree + k ≤ m →
      ∀ A : V k, Q * (A : MvPolynomial (Fin 2) ℝ) ∈ V m := fun Q k m h A =>
    (memV _ _).mpr ((totalDegree_mul _ _).trans
      ((Nat.add_le_add_left ((memV _ _).mp A.2) _).trans h))
  let mulL : ∀ (Q : MvPolynomial (Fin 2) ℝ) (k m : ℕ), Q.totalDegree + k ≤ m →
      (V k →ₗ[ℝ] V m) := fun Q k m h =>
    LinearMap.codRestrict (V m) ((LinearMap.mulLeft ℝ Q).comp (V k).subtype) (mulmem Q k m h)
  let φ : (V (n + b) × V (n + a)) →ₗ[ℝ] V (n + a + b) :=
    LinearMap.coprod (mulL F (n + b) (n + a + b) (by omega))
      (mulL G (n + a) (n + a + b) (by omega))
  let ψ : V n →ₗ[ℝ] (V (n + b) × V (n + a)) :=
    LinearMap.prod (-(mulL G n (n + b) (by omega))) (mulL F n (n + a) (by omega))
  have h1 : LinearMap.range φ ≤ LinearMap.ker ev := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    funext z
    show eval (z : Fin 2 → ℝ) (F * (x.1 : MvPolynomial (Fin 2) ℝ) +
      G * (x.2 : MvPolynomial (Fin 2) ℝ)) = 0
    rw [map_add, map_mul, map_mul, (hZ z z.2).1, (hZ z z.2).2, zero_mul, zero_mul, add_zero]
  have h2 : LinearMap.ker φ ≤ LinearMap.range ψ := by
    intro x hx
    have e : F * (x.1 : MvPolynomial (Fin 2) ℝ) + G * (x.2 : MvPolynomial (Fin 2) ℝ) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hFB : F ∣ (x.2 : MvPolynomial (Fin 2) ℝ) := by
      have hp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
      have h : F ∣ G * (x.2 : MvPolynomial (Fin 2) ℝ) :=
        ⟨-(x.1 : MvPolynomial (Fin 2) ℝ), by linear_combination e⟩
      exact (hp.dvd_or_dvd h).resolve_left hdvd
    obtain ⟨Cq, hC⟩ := hFB
    have hx1 : (x.1 : MvPolynomial (Fin 2) ℝ) = -(G * Cq) := by
      have h : F * ((x.1 : MvPolynomial (Fin 2) ℝ) + G * Cq) = 0 := by
        rw [hC] at e
        linear_combination e
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hF.ne_zero)
    have hCd : Cq.totalDegree ≤ n := by
      by_cases h0 : Cq = 0
      · rw [h0, totalDegree_zero]
        exact Nat.zero_le _
      · have h := (memV _ _).mp x.2.2
        rw [hC, totalDegree_mul_of_isDomain hF.ne_zero h0] at h
        omega
    refine ⟨⟨Cq, (memV _ _).mpr hCd⟩, ?_⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show -(G * Cq) = (x.1 : MvPolynomial (Fin 2) ℝ)
      rw [hx1]
    · show F * Cq = (x.2 : MvPolynomial (Fin 2) ℝ)
      rw [hC]
  have r1 := LinearMap.finrank_range_add_finrank_ker ev
  have r2 := LinearMap.finrank_range_add_finrank_ker φ
  have m1 := Submodule.finrank_mono h1
  have m2 : Module.finrank ℝ (LinearMap.ker φ) ≤ Module.finrank ℝ (V n) :=
    (Submodule.finrank_mono h2).trans (LinearMap.finrank_range_le ψ)
  have t : Module.finrank ℝ (LinearMap.range ev) = n := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe, hn]
  rw [t] at r1
  rw [Module.finrank_prod] at r2
  simp only [finrank_V] at r1 r2 m2
  have main : n + (idx (n + b)).card + (idx (n + a)).card ≤
      (idx (n + a + b)).card + (idx n).card := by omega
  have e1 := two_mul_card_idx (n + a + b)
  have e2 := two_mul_card_idx (n + b)
  have e3 := two_mul_card_idx (n + a)
  have e4 := two_mul_card_idx n
  have fin : 2 * n ≤ 2 * (a * b) := by nlinarith
  omega

theorem smooth (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (d : ℕ) (hd : F.totalDegree ≤ d) (Z : Finset ℝ²)
    (hZ : ∀ p ∈ Z, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0) :
    Z.card ≤ d * d := by
  have key : ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree < F.totalDegree →
      ¬ F ∣ G := by
    rintro G hG hlt ⟨H, hH⟩
    have hH0 : H ≠ 0 := fun h => hG (by rw [hH, h, mul_zero])
    rw [hH, totalDegree_mul_of_isDomain hF.ne_zero hH0] at hlt
    omega
  by_cases h0 : pderiv 1 F = 0
  · have hvars : ∀ m ∈ F.support, m 1 = 0 := by
      intro m hm
      by_contra h1
      have hle : Finsupp.single (1 : Fin 2) 1 ≤ m :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
      have h := coeff_pderiv (i := (1 : Fin 2)) F (m - Finsupp.single 1 1)
      rw [h0, coeff_zero, tsub_add_cancel_of_le hle] at h
      rcases mul_eq_zero.mp h.symm with h3 | h3
      · exact (mem_support_iff.mp hm) h3
      · exact (Nat.cast_add_one_ne_zero _) h3
    suffices he : Z = ∅ by
      rw [he]
      simp
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨G, hGdef⟩ : ∃ G : MvPolynomial (Fin 2) ℝ, G = X 0 - C (p 0) := ⟨_, rfl⟩
    have hG0 : G ≠ 0 := by
      intro h
      have e := congrArg (eval (fun _ : Fin 2 => p 0 + 1)) h
      simp [hGdef] at e
    have hGd : G.totalDegree ≤ 1 := by
      rw [hGdef]
      exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    let Y : Finset (Fin 2 → ℝ) :=
      (Finset.range (F.totalDegree + 1)).image (fun t : ℕ => ![p 0, (t : ℝ)])
    have hY : Y.card = F.totalDegree + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro s t h
      have e := congrFun h 1
      simpa using e
    have hYz : ∀ y ∈ Y, eval y F = 0 ∧ eval y G = 0 := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨?_, by simp [hGdef]⟩
      refine Eq.trans ?_ (hZ p hp).1
      rw [eval_eq', eval_eq']
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hvars m hm]
      simp
    have hb := bez F G hF (key G hG0 (by omega)) Y hYz
    have h3 : F.totalDegree * G.totalDegree ≤ F.totalDegree * 1 := Nat.mul_le_mul_left _ hGd
    omega
  · have hlt : (pderiv 1 F).totalDegree < F.totalDegree := by
      have h : (pderiv 1 F).totalDegree ≤ F.totalDegree - 1 := by
        refine Finset.sup_le (fun m hm => ?_)
        have hc := mem_support_iff.mp hm
        rw [coeff_pderiv] at hc
        have hm' : m + Finsupp.single 1 1 ∈ F.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hc)
        have h := le_totalDegree hm'
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at h
        omega
      omega
    let Z' : Finset (Fin 2 → ℝ) := Z.image (fun p i => p i)
    have hZ' : ∀ z ∈ Z', eval z F = 0 ∧ eval z (pderiv 1 F) = 0 := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact hZ p hp
    have hb := bez F (pderiv 1 F) hF (key _ h0 hlt) Z' hZ'
    have hc : Z'.card = Z.card :=
      Finset.card_image_of_injective _ (fun p q h => PiLp.ext (fun i => congrFun h i))
    rw [hc] at hb
    exact hb.trans (Nat.mul_le_mul hd (le_of_lt (hlt.trans_le hd)))

end OMABez

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro d δ hδ
  refine ⟨Nat.ceil (6 * ((d * d : ℕ) : ℝ) / δ) + 1, ?_⟩
  intro n hn S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T hT hinj hprop
  let bad : MvPolynomial (Fin 2) ℝ → Finset S := fun P =>
    Finset.univ.filter (fun x : S => eval (fun i => (x : ℝ²) i) P = 0 ∧
      eval (fun i => (x : ℝ²) i) (pderiv 1 P) = 0)
  have hbad : ∀ P : MvPolynomial (Fin 2) ℝ, Irreducible P → 2 ≤ P.totalDegree →
      P.totalDegree ≤ d → (bad P).card ≤ d * d := by
    intro P hP h2 hd
    have h := OMABez.smooth P hP h2 d hd ((bad P).image Subtype.val) (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hx).2)
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
  have hSu : (Finset.univ : Finset S).card ≤ n := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact hSn
  have hline : ∀ t ∈ T, line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)] =
      line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] := by
    intro t ht
    obtain ⟨_, _, _, h01, h02, _, hcol⟩ := hprop t ht
    have n12 : (t.1 : ℝ²) ≠ (t.2.1 : ℝ²) := fun h => h01 (by rw [h])
    have n13 : (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) := fun h => h02 (by rw [h])
    have m3 : (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n12
    have m2 : (t.2.1 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n13
    exact le_antisymm
      (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ _ _) m3)
      (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ _ _) m2)
  have count : ∀ (U : Finset (S × S × S)) (P : MvPolynomial (Fin 2) ℝ)
      (f : S × S × S → S × S), U ⊆ T → Irreducible P → 2 ≤ P.totalDegree →
      P.totalDegree ≤ d → (∀ t ∈ U, (f t).1 ∈ bad P) → Set.InjOn f (U : Set (S × S × S)) →
      U.card ≤ (d * d) * n := by
    intro U P f _ hP h2 hd hmem hf
    have h : U.card ≤ (bad P ×ˢ (Finset.univ : Finset S)).card :=
      Finset.card_le_card_of_injOn f (fun t ht => Finset.mem_coe.mpr
        (Finset.mem_product.mpr ⟨hmem t (Finset.mem_coe.mp ht), Finset.mem_univ _⟩)) hf
    rw [Finset.card_product] at h
    exact h.trans (Nat.mul_le_mul (hbad P hP h2 hd) hSu)
  let B1 := T.filter (fun t => eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) = 0)
  let B2 := T.filter (fun t => eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 G) = 0)
  let B3 := T.filter (fun t => eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 H) = 0)
  let T1 := T.filter (fun t => eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
    eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 G) ≠ 0 ∧
    eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 H) ≠ 0)
  have c1 : B1.card ≤ (d * d) * n := by
    refine count B1 F (fun t => (t.1, t.2.1)) (Finset.filter_subset _ _) hF hF2 hFd ?_ ?_
    · intro t ht
      obtain ⟨htT, h0⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprop t htT).1, h0⟩
    · intro t ht u hu h
      have htT := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have huT := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      apply hinj htT huT
      show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (u.1 : ℝ²), (u.2.1 : ℝ²)]
      rw [e1, e2]
  have c2 : B2.card ≤ (d * d) * n := by
    refine count B2 G (fun t => (t.2.1, t.1)) (Finset.filter_subset _ _) hG hG2 hGd ?_ ?_
    · intro t ht
      obtain ⟨htT, h0⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprop t htT).2.1, h0⟩
    · intro t ht u hu h
      have htT := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have huT := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      apply hinj htT huT
      show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (u.1 : ℝ²), (u.2.1 : ℝ²)]
      rw [e1, e2]
  have c3 : B3.card ≤ (d * d) * n := by
    refine count B3 H (fun t => (t.2.2, t.1)) (Finset.filter_subset _ _) hH hH2 hHd ?_ ?_
    · intro t ht
      obtain ⟨htT, h0⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprop t htT).2.2.1, h0⟩
    · intro t ht u hu h
      have htT := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have huT := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      apply hinj htT huT
      show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (u.1 : ℝ²), (u.2.1 : ℝ²)]
      rw [← hline t htT, ← hline u huT, e1, e2]
  have hcover : T ⊆ T1 ∪ B1 ∪ B2 ∪ B3 := by
    intro t ht
    by_cases h1 : eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h1⟩)))
    by_cases h2 : eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 G) = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ht, h2⟩))
    by_cases h3 : eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 H) = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h3⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨ht, h1, h2, h3⟩)))
  have hsum : T.card ≤ T1.card + 3 * ((d * d) * n) := by
    have h := Finset.card_le_card hcover
    have u1 := Finset.card_union_le (T1 ∪ B1 ∪ B2) B3
    have u2 := Finset.card_union_le (T1 ∪ B1) B2
    have u3 := Finset.card_union_le T1 B1
    omega
  have hsumr : (T.card : ℝ) ≤ (T1.card : ℝ) + 3 * (((d * d : ℕ) : ℝ) * (n : ℝ)) := by
    exact_mod_cast hsum
  have hbig : 6 * ((d * d : ℕ) : ℝ) ≤ (n : ℝ) * δ := by
    have h : 6 * ((d * d : ℕ) : ℝ) / δ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    exact (div_le_iff₀ hδ).mp h
  have hprod := mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨T1, Finset.filter_subset _ _, ?_, fun t ht => (Finset.mem_filter.mp ht).2⟩
  nlinarith
