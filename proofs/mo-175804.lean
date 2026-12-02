import OMAStatements.S_mo_175804
open OMA.S_mo_175804
open scoped BigOperators

namespace Task

def liftVar : Vars 2 → Vars 4
  | none => none
  | some (Sum.inl i) => some (Sum.inl i)
  | some (Sum.inr j) => some (Sum.inr (Fin.castLE (by norm_num) j))

lemma liftVar_injective : Function.Injective liftVar := by
  intro x y h
  cases x with
  | none => cases y with
    | none => rfl
    | some y => cases y with
      | inl i => simp [liftVar] at h
      | inr j => simp [liftVar] at h
  | some x => cases x with
    | inl i => cases y with
      | none => simp [liftVar] at h
      | some y => cases y with
        | inl k => simp [liftVar] at h; exact congrArg (fun z => some (Sum.inl z)) h
        | inr j => simp [liftVar] at h
    | inr j => cases y with
      | none => simp [liftVar] at h
      | some y => cases y with
        | inl k => simp [liftVar] at h
        | inr l =>
          simp [liftVar] at h
          exact congrArg (fun z => some (Sum.inr z)) (h)

noncomputable def lift (m : Vars 2 →₀ ℕ) : Vars 4 →₀ ℕ := m.mapDomain liftVar

lemma lift_injective : Function.Injective lift := Finsupp.mapDomain_injective liftVar_injective

noncomputable def gproj : Vars 4 → Poly 2
  | none => r 2
  | some (Sum.inl i) => s 2 i
  | some (Sum.inr i) =>
      if i = 0 then d (0 : Fin 2) else if i = 1 then d (1 : Fin 2) else 0

lemma project_eq (P : Poly 4) :
    project P = MvPolynomial.eval₂ MvPolynomial.C gproj P := rfl

lemma eval₂_g_liftVar (v : Vars 2) :
    gproj (liftVar v) = MvPolynomial.X v := by
  cases v with
  | none => rfl
  | some v => cases v with
    | inl i => rfl
    | inr j =>
      fin_cases j
      · rfl
      · rfl

lemma project_monomial_lift (m : Vars 2 →₀ ℕ) (c : ℚ) :
    project (MvPolynomial.monomial (lift m) c) = MvPolynomial.monomial m c := by
  rw [project_eq, MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [lift, Finsupp.prod_mapDomain_index_inj liftVar_injective]
  apply Finsupp.prod_congr
  intro v hv
  rw [eval₂_g_liftVar]

lemma coeff_project (P : Poly 4) (m : Vars 2 →₀ ℕ) :
    MvPolynomial.coeff m (project P) = MvPolynomial.coeff (lift m) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    by_cases hd : u ∈ Set.range lift
    · obtain ⟨m', rfl⟩ := hd
      rw [project_monomial_lift]
      by_cases hmm : m' = m
      · subst hmm
        simp
      · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp [hmm, lift_injective.ne hmm]
    · have hd' : ∃ b, b ∉ Set.range liftVar ∧ u b ≠ 0 := by
        by_contra h
        apply hd
        change u ∈ Set.range (Finsupp.mapDomain liftVar)
        rw [Finsupp.mem_range_mapDomain_iff liftVar liftVar_injective]
        intro b hb
        by_contra hdb
        exact h ⟨b, hb, hdb⟩
      obtain ⟨b, hb, hub⟩ := hd'
      have hbzero : gproj b = 0 := by
        cases b with
        | none => exact absurd ⟨none, rfl⟩ hb
        | some b => cases b with
          | inl i => exact absurd ⟨some (Sum.inl i), rfl⟩ hb
          | inr i =>
            simp only [Set.mem_range] at hb
            by_cases h0 : i = 0
            · exact absurd ⟨some (Sum.inr 0), by simp [liftVar, h0]⟩ hb
            · by_cases h1 : i = 1
              · exact absurd ⟨some (Sum.inr 1), by simp [liftVar, h1]⟩ hb
              · simp [gproj, h0, h1]
      have hproj : project (MvPolynomial.monomial u c) = 0 := by
        rw [project_eq, MvPolynomial.eval₂_monomial]
        have hmem : b ∈ u.support := Finsupp.mem_support_iff.mpr hub
        have hprod : u.prod (fun v k => gproj v ^ k) = 0 := by
          apply Finset.prod_eq_zero hmem
          dsimp
          rw [hbzero]
          exact zero_pow hub
        rw [hprod, mul_zero]
      rw [hproj, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_monomial]
      have hne : u ≠ lift m := by
        intro h
        exact hd ⟨m, h.symm⟩
      simp [hne]
  | add p q hp hq =>
    have hadd : project (p + q) = project p + project q := by
      rw [project_eq, project_eq, project_eq]
      exact MvPolynomial.eval₂_add _ _
    rw [hadd, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

lemma permVars_bijective (σ : Equiv.Perm (Fin 4)) : Function.Bijective (permVars σ) := by
  constructor
  · intro x y h
    cases x with
    | none => cases y with
      | none => rfl
      | some y => cases y with
        | inl i => simp [permVars] at h
        | inr i => simp [permVars] at h
    | some x => cases x with
      | inl i => cases y with
        | none => simp [permVars] at h
        | some y => cases y with
          | inl j =>
            simp [permVars] at h
            exact congrArg (fun z => some (Sum.inl z)) h
          | inr j => simp [permVars] at h
      | inr i => cases y with
        | none => simp [permVars] at h
        | some y => cases y with
          | inl j => simp [permVars] at h
          | inr j =>
            simp [permVars] at h
            exact congrArg (fun z => some (Sum.inr z)) h
  · intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some y => cases y with
      | inl i => exact ⟨some (Sum.inl (σ.symm i)), by simp [permVars]⟩
      | inr i => exact ⟨some (Sum.inr (σ.symm i)), by simp [permVars]⟩

lemma coeff_perm_of_symmetric {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (σ : Equiv.Perm (Fin 4)) (d : Vars 4 →₀ ℕ) :
    MvPolynomial.coeff (d.mapDomain (permVars σ)) P = MvPolynomial.coeff d P := by
  have h := MvPolynomial.coeff_rename_mapDomain _ (permVars_bijective σ).1 P d
  rw [hP σ] at h
  exact h

lemma coeff_project_perm {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (σ : Equiv.Perm (Fin 4)) {m m' : Vars 2 →₀ ℕ}
    (h : (lift m).mapDomain (permVars σ) = lift m') :
    MvPolynomial.coeff m' (project P) = MvPolynomial.coeff m (project P) := by
  rw [coeff_project, coeff_project, ← h]
  exact coeff_perm_of_symmetric hP σ (lift m)

lemma wc_mul_of_isWeightedHomogeneous {σ : Type*} [DecidableEq σ] {w : σ → ℕ} {q : ℕ}
    {Q H : MvPolynomial σ ℚ} (hQ : Q.IsWeightedHomogeneous w q) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w (n + q) (Q * H) =
      Q * MvPolynomial.weightedHomogeneousComponent w n H := by
  ext d
  classical
  by_cases hd : Finsupp.weight w d = n + q
  · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hd]
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hwt : Finsupp.weight w x.1 + Finsupp.weight w x.2 = n + q := by
      have := congrArg (Finsupp.weight w) hsum
      rw [map_add, hd] at this
      exact this
    by_cases hq : Finsupp.weight w x.1 = q
    · have hh : Finsupp.weight w x.2 = n := by omega
      simp [MvPolynomial.coeff_weightedHomogeneousComponent, hh]
    · have hQz := hQ.coeff_eq_zero x.1 hq
      simp [hQz]
  · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg hd]
    symm
    apply (hQ.mul (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n H)).coeff_eq_zero d
    intro hh
    apply hd
    omega

lemma isHomogeneous_of_mul_of_isHomogeneous {σ : Type*} [DecidableEq σ] {q n : ℕ}
    {Q H F : MvPolynomial σ ℚ} (hQ : Q.IsHomogeneous q) (hQne : Q ≠ 0)
    (hF : F.IsHomogeneous n) (hq : q ≤ n) (h : Q * H = F) :
    H.IsHomogeneous (n - q) := by
  intro d hd
  by_cases hk : Finsupp.weight (fun _ => 1) d = n - q
  · exact hk
  · exfalso
    let k := Finsupp.weight (fun _ => 1) d
    have hkne : k + q ≠ n := by omega
    have hcomp := wc_mul_of_isWeightedHomogeneous (w := fun _ => 1) (q := q) (H := H) hQ k
    rw [h] at hcomp
    have hzero : MvPolynomial.weightedHomogeneousComponent (fun _ => 1) (k + q) F = 0 :=
      hF.weightedHomogeneousComponent_ne (k + q) hkne
    rw [hzero] at hcomp
    have hHzero : MvPolynomial.weightedHomogeneousComponent (fun _ => 1) k H = 0 := by
      rcases mul_eq_zero.mp hcomp.symm with hQ' | hH'
      · exact absurd hQ' hQne
      · exact hH'
    have hcoeff : MvPolynomial.coeff d (MvPolynomial.weightedHomogeneousComponent (fun _ => 1) k H) =
        MvPolynomial.coeff d H := by
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
    rw [hHzero, MvPolynomial.coeff_zero] at hcoeff
    exact hd hcoeff.symm

lemma isHomogeneous_project {P : Poly 4} {k : ℕ} (hP : P.IsHomogeneous k) :
    (project P).IsHomogeneous k := by
  intro d hd
  rw [coeff_project] at hd
  have h := hP hd
  change Finsupp.weight (fun _ => 1) d = k
  change Finsupp.weight (fun _ => 1) (lift d) = k at h
  rw [← Finsupp.degree_eq_weight_one] at h ⊢
  rw [lift, Finsupp.degree_mapDomain] at h
  exact h

lemma quartic_hom {n : ℕ} {u v : Poly n} (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) :
    (quartic u v).IsHomogeneous 4 := by
  unfold quartic
  dsimp
  let a := r n - s n 0 - s n 1 - s n 2 - s n 3
  let b := r n + s n 0 + s n 1 - s n 2 - s n 3
  let c := r n + s n 0 - s n 1 + s n 2 + s n 3
  let e := r n - s n 0 + s n 1 + s n 2 + s n 3
  change ((u ^ 2 - b * c) * (u ^ 2 - a * e) +
      (v ^ 2 - a * c) * (v ^ 2 - b * e) +
      2 * u ^ 2 * v ^ 2 - a * b * c * e).IsHomogeneous 4
  have hr : (r n).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ _
  have hs : ∀ i, (s n i).IsHomogeneous 1 := fun i => MvPolynomial.isHomogeneous_X ℚ _
  have ha : a.IsHomogeneous 1 := by
    dsimp [a]
    exact (((hr.sub (hs 0)).sub (hs 1)).sub (hs 2)).sub (hs 3)
  have hb : b.IsHomogeneous 1 := by
    dsimp [b]
    exact (((hr.add (hs 0)).add (hs 1)).sub (hs 2)).sub (hs 3)
  have hc : c.IsHomogeneous 1 := by
    dsimp [c]
    exact (((hr.add (hs 0)).sub (hs 1)).add (hs 2)).add (hs 3)
  have he : e.IsHomogeneous 1 := by
    dsimp [e]
    exact (((hr.sub (hs 0)).add (hs 1)).add (hs 2)).add (hs 3)
  have hu2 : (u ^ 2).IsHomogeneous 2 := by simpa using hu.pow 2
  have hv2 : (v ^ 2).IsHomogeneous 2 := by simpa using hv.pow 2
  have hbc : (b * c).IsHomogeneous 2 := by simpa using hb.mul hc
  have hae : (a * e).IsHomogeneous 2 := by simpa using ha.mul he
  have hac : (a * c).IsHomogeneous 2 := by simpa using ha.mul hc
  have hbe : (b * e).IsHomogeneous 2 := by simpa using hb.mul he
  have h1 : (u ^ 2 - b * c).IsHomogeneous 2 := hu2.sub hbc
  have h2 : (u ^ 2 - a * e).IsHomogeneous 2 := hu2.sub hae
  have h3 : (v ^ 2 - a * c).IsHomogeneous 2 := hv2.sub hac
  have h4 : (v ^ 2 - b * e).IsHomogeneous 2 := hv2.sub hbe
  have hp1 : ((u ^ 2 - b * c) * (u ^ 2 - a * e)).IsHomogeneous 4 := by simpa using h1.mul h2
  have hp2 : ((v ^ 2 - a * c) * (v ^ 2 - b * e)).IsHomogeneous 4 := by simpa using h3.mul h4
  have hp3 : (2 * u ^ 2 * v ^ 2).IsHomogeneous 4 := by
    have h2C : ((2 : Poly n).IsHomogeneous 0) := by
      change (MvPolynomial.C 2).IsHomogeneous 0
      exact MvPolynomial.isHomogeneous_C _ 2
    have := (h2C.mul hu2).mul hv2
    simpa using this
  have hp4 : (a * b * c * e).IsHomogeneous 4 := by
    have := ((ha.mul hb).mul hc).mul he
    simpa using this
  exact ((hp1.add hp2).add hp3).sub hp4

lemma Q_hom : Q.IsHomogeneous 4 := by
  unfold Q
  exact quartic_hom (MvPolynomial.isHomogeneous_X ℚ _) (MvPolynomial.isHomogeneous_X ℚ _)

noncomputable def point1 : Vars 2 → ℚ
  | some (Sum.inr j) => if j = 0 then 1 else 0
  | _ => 0

lemma Q_ne : Q ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval point1) h
  simp [Q, quartic, r, s, d, point1] at this

noncomputable def la : Poly 2 := r 2 - s 2 0 - s 2 1 - s 2 2 - s 2 3
noncomputable def lb : Poly 2 := r 2 + s 2 0 + s 2 1 - s 2 2 - s 2 3
noncomputable def lc : Poly 2 := r 2 + s 2 0 - s 2 1 + s 2 2 + s 2 3
noncomputable def le : Poly 2 := r 2 - s 2 0 + s 2 1 + s 2 2 + s 2 3

lemma Q_eq : Q = (d (0 : Fin 2) ^ 2 + d (1 : Fin 2) ^ 2) ^ 2
    - (la * le + lb * lc) * d (0 : Fin 2) ^ 2
    - (lb * le + la * lc) * d (1 : Fin 2) ^ 2
    + la * lb * lc * le := by
  unfold Q quartic la lb lc le
  ring

lemma wc_mul_eq_zero_of_lt {σ : Type*} [DecidableEq σ] {w : σ → ℕ} {q n : ℕ}
    {Q H : MvPolynomial σ ℚ} (hQ : Q.IsWeightedHomogeneous w q) (hn : n < q) :
    MvPolynomial.weightedHomogeneousComponent w n (Q * H) = 0 := by
  ext d
  classical
  by_cases hd : Finsupp.weight w d = n
  · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hd]
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hwt : Finsupp.weight w x.1 + Finsupp.weight w x.2 = n := by
      have := congrArg (Finsupp.weight w) hsum
      rw [map_add, hd] at this
      exact this
    have hq : Finsupp.weight w x.1 ≠ q := by omega
    have hQz := hQ.coeff_eq_zero x.1 hq
    simp [hQz]
  · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg hd, MvPolynomial.coeff_zero]

noncomputable def Q0 : Poly 2 := la * lb * lc * le
noncomputable def Q2 : Poly 2 :=
  -(la * le + lb * lc) * d (0 : Fin 2) ^ 2 - (lb * le + la * lc) * d (1 : Fin 2) ^ 2
noncomputable def Q4 : Poly 2 := (d (0 : Fin 2) ^ 2 + d (1 : Fin 2) ^ 2) ^ 2

lemma Q_sum : Q = Q4 + Q2 + Q0 := by
  rw [Q_eq]
  unfold Q4 Q2 Q0
  ring

noncomputable def wd : Vars 2 → ℕ
  | some (Sum.inr _) => 1
  | _ => 0

lemma la_weight : la.IsWeightedHomogeneous wd 0 := by
  unfold la r s
  have hR : (MvPolynomial.X none : Poly 2).IsWeightedHomogeneous wd 0 := by
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd none
  have hs : ∀ i, (MvPolynomial.X (some (Sum.inl i)) : Poly 2).IsWeightedHomogeneous wd 0 := by
    intro i
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inl i))
  exact (((hR.sub (hs 0)).sub (hs 1)).sub (hs 2)).sub (hs 3)

lemma lb_weight : lb.IsWeightedHomogeneous wd 0 := by
  unfold lb r s
  have hR : (MvPolynomial.X none : Poly 2).IsWeightedHomogeneous wd 0 := by
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd none
  have hs : ∀ i, (MvPolynomial.X (some (Sum.inl i)) : Poly 2).IsWeightedHomogeneous wd 0 := by
    intro i
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inl i))
  exact (((hR.add (hs 0)).add (hs 1)).sub (hs 2)).sub (hs 3)

lemma lc_weight : lc.IsWeightedHomogeneous wd 0 := by
  unfold lc r s
  have hR : (MvPolynomial.X none : Poly 2).IsWeightedHomogeneous wd 0 := by
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd none
  have hs : ∀ i, (MvPolynomial.X (some (Sum.inl i)) : Poly 2).IsWeightedHomogeneous wd 0 := by
    intro i
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inl i))
  exact (((hR.add (hs 0)).sub (hs 1)).add (hs 2)).add (hs 3)

lemma le_weight : le.IsWeightedHomogeneous wd 0 := by
  unfold le r s
  have hR : (MvPolynomial.X none : Poly 2).IsWeightedHomogeneous wd 0 := by
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd none
  have hs : ∀ i, (MvPolynomial.X (some (Sum.inl i)) : Poly 2).IsWeightedHomogeneous wd 0 := by
    intro i
    simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inl i))
  exact (((hR.sub (hs 0)).add (hs 1)).add (hs 2)).add (hs 3)

lemma Q0_weight : Q0.IsWeightedHomogeneous wd 0 := by
  unfold Q0
  simpa using ((la_weight.mul lb_weight).mul lc_weight).mul le_weight

lemma d0_weight : (d (0 : Fin 2)).IsWeightedHomogeneous wd 1 := by
  unfold d
  simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inr 0))

lemma d1_weight : (d (1 : Fin 2)).IsWeightedHomogeneous wd 1 := by
  unfold d
  simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd (some (Sum.inr 1))

lemma Q2_weight : Q2.IsWeightedHomogeneous wd 2 := by
  unfold Q2
  have h0 : (la * le + lb * lc).IsWeightedHomogeneous wd 0 :=
    (la_weight.mul le_weight).add (lb_weight.mul lc_weight)
  have h1 : (lb * le + la * lc).IsWeightedHomogeneous wd 0 :=
    (lb_weight.mul le_weight).add (la_weight.mul lc_weight)
  have hd0 : (d (0 : Fin 2) ^ 2).IsWeightedHomogeneous wd 2 := by simpa using d0_weight.pow 2
  have hd1 : (d (1 : Fin 2) ^ 2).IsWeightedHomogeneous wd 2 := by simpa using d1_weight.pow 2
  exact ((h0.neg.mul hd0).sub (h1.mul hd1))

lemma Q4_weight : Q4.IsWeightedHomogeneous wd 4 := by
  unfold Q4
  have hd0 : (d (0 : Fin 2) ^ 2).IsWeightedHomogeneous wd 2 := by simpa using d0_weight.pow 2
  have hd1 : (d (1 : Fin 2) ^ 2).IsWeightedHomogeneous wd 2 := by simpa using d1_weight.pow 2
  have h := (hd0.add hd1).pow 2
  simpa using h

lemma wc0_Q_mul (H : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd 0 (Q * H) =
      Q0 * MvPolynomial.weightedHomogeneousComponent wd 0 H := by
  have hprod : Q * H = Q4 * H + Q2 * H + Q0 * H := by
    rw [Q_sum]
    ring
  rw [hprod, map_add, map_add]
  rw [wc_mul_eq_zero_of_lt Q4_weight (by norm_num : (0:ℕ) < 4)]
  rw [wc_mul_eq_zero_of_lt Q2_weight (by norm_num : (0:ℕ) < 2)]
  rw [wc_mul_of_isWeightedHomogeneous (w := wd) (q := 0) Q0_weight 0]
  simp

lemma wc1_Q_mul (H : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd 1 (Q * H) =
      Q0 * MvPolynomial.weightedHomogeneousComponent wd 1 H := by
  have hprod : Q * H = Q4 * H + Q2 * H + Q0 * H := by
    rw [Q_sum]
    ring
  rw [hprod, map_add, map_add]
  rw [wc_mul_eq_zero_of_lt Q4_weight (by norm_num : (1:ℕ) < 4)]
  rw [wc_mul_eq_zero_of_lt Q2_weight (by norm_num : (1:ℕ) < 2)]
  rw [wc_mul_of_isWeightedHomogeneous (w := wd) (q := 0) Q0_weight 1]
  simp

lemma wc2_Q_mul (H : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd 2 (Q * H) =
      Q0 * MvPolynomial.weightedHomogeneousComponent wd 2 H +
        Q2 * MvPolynomial.weightedHomogeneousComponent wd 0 H := by
  have hprod : Q * H = Q4 * H + Q2 * H + Q0 * H := by
    rw [Q_sum]
    ring
  rw [hprod, map_add, map_add]
  rw [wc_mul_eq_zero_of_lt Q4_weight (by norm_num : (2:ℕ) < 4)]
  rw [wc_mul_of_isWeightedHomogeneous (w := wd) (q := 2) Q2_weight 0]
  rw [wc_mul_of_isWeightedHomogeneous (w := wd) (q := 0) Q0_weight 2]
  simp [add_comm]

lemma wd_le_one (v : Vars 2) : wd v ≤ (fun _ => 1) v := by
  cases v with
  | none => simp [wd]
  | some v => cases v with
    | inl i => simp [wd]
    | inr j => simp [wd]

lemma H_decomp {H : Poly 2} (hH : H.IsHomogeneous 2) :
    H = MvPolynomial.weightedHomogeneousComponent wd 0 H +
        MvPolynomial.weightedHomogeneousComponent wd 1 H +
        MvPolynomial.weightedHomogeneousComponent wd 2 H := by
  ext d
  by_cases hd : MvPolynomial.coeff d H = 0
  · simp [MvPolynomial.coeff_weightedHomogeneousComponent, hd]
  · have hmem : d ∈ H.support := MvPolynomial.mem_support_iff.mpr hd
    have hdeg : Finsupp.weight (fun _ => 1) d = 2 := hH hd
    have hle : Finsupp.weight wd d ≤ 2 := by
      calc
        Finsupp.weight wd d ≤ Finsupp.weight (fun _ => 1) d := by
          unfold Finsupp.weight
          apply Finsupp.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left _ (wd_le_one i)
        _ = 2 := hdeg
    have hcases : Finsupp.weight wd d = 0 ∨ Finsupp.weight wd d = 1 ∨ Finsupp.weight wd d = 2 := by omega
    rcases hcases with h | h | h <;>
      simp [MvPolynomial.coeff_weightedHomogeneousComponent, h]

lemma exists_perm_mapping_support (S : Finset (Fin 4)) (hS : S.card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i ∈ S, σ i = 0 ∨ σ i = 1 := by
  classical
  have hcard : Fintype.card S ≤ Fintype.card (Fin 2) := by
    simpa using hS
  obtain ⟨g'⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g : S → Fin 4 := fun x => Fin.castLE (by norm_num : 2 ≤ 4) (g' x)
  have hg : Function.Injective g := by
    intro x y h
    apply g'.injective
    exact Fin.castLE_injective (by norm_num : 2 ≤ 4) h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => (x : Fin 4)) g
    Subtype.val_injective hg
  refine ⟨σ, fun i hi => ?_⟩
  have hi' := hσ ⟨i, hi⟩
  change σ i = Fin.castLE (by norm_num : 2 ≤ 4) (g' ⟨i, hi⟩) at hi'
  have hlt : (σ i).val < 2 := by
    rw [hi']
    exact (g' ⟨i, hi⟩).isLt
  have hval : (σ i).val = 0 ∨ (σ i).val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

lemma not_mem_range_liftVar {b : Vars 4} (hb : b ∉ Set.range liftVar) :
    ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ b = some (Sum.inr j) := by
  cases b with
  | none => exact absurd ⟨none, rfl⟩ hb
  | some b => cases b with
    | inl i => exact absurd ⟨some (Sum.inl i), rfl⟩ hb
    | inr j =>
      by_cases h0 : j = 0
      · exact absurd ⟨some (Sum.inr 0), by simp [liftVar, h0]⟩ hb
      · by_cases h1 : j = 1
        · exact absurd ⟨some (Sum.inr 1), by simp [liftVar, h1]⟩ hb
        · refine ⟨j, ?_, rfl⟩
          fin_cases j <;> simp_all

lemma coeff_eq_zero_of_project_eq_zero {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hproj : project P = 0) {u : Vars 4 →₀ ℕ}
    (hu : (Finset.univ.filter (fun i : Fin 4 => u (some (Sum.inr i)) ≠ 0)).card ≤ 2) :
    MvPolynomial.coeff u P = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_mapping_support _ hu
  have hperm := coeff_perm_of_symmetric hP σ u
  have hrange : u.mapDomain (permVars σ) ∈ Set.range lift := by
    change u.mapDomain (permVars σ) ∈ Set.range (Finsupp.mapDomain liftVar)
    rw [Finsupp.mem_range_mapDomain_iff liftVar liftVar_injective]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := not_mem_range_liftVar hb
    let a : Vars 4 := some (Sum.inr (σ.symm j))
    have hab : permVars σ a = some (Sum.inr j) := by
      simp [permVars, a]
    rw [← hab, Finsupp.mapDomain_apply (permVars_bijective σ).1]
    by_contra hua
    have hmem : σ.symm j ∈ Finset.univ.filter (fun i : Fin 4 => u (some (Sum.inr i)) ≠ 0) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hua⟩
    have hcon := hσ _ hmem
    rw [Equiv.apply_symm_apply] at hcon
    rcases hcon with h | h <;> rcases hj with hj' | hj' <;> simp [h, hj'] at *
  obtain ⟨m, hm⟩ := hrange
  have hcoeff : MvPolynomial.coeff (u.mapDomain (permVars σ)) P = 0 := by
    rw [← hm, ← coeff_project, hproj, MvPolynomial.coeff_zero]
  rw [hperm] at hcoeff
  exact hcoeff

lemma support_card_le_sum {α : Type*} [DecidableEq α] {m : α →₀ ℕ} :
    m.support.card ≤ m.sum (fun _ k => k) := by
  have h := Finset.card_nsmul_le_sum m.support (fun x => m x) 1
    (fun x hx => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
  change m.support.card ≤ ∑ x ∈ m.support, m x
  simpa using h

lemma dsupport_card_le_support (m : Vars 4 →₀ ℕ) :
    (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card ≤ m.support.card := by
  classical
  let S := Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)
  have himg : S.image (fun i => (some (Sum.inr i) : Vars 4)) ⊆ m.support := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
  have hcard := Finset.card_le_card himg
  have hinj : Function.Injective (fun i => (some (Sum.inr i) : Vars 4)) := by
    intro i j h
    exact Sum.inr.inj (Option.some.inj h)
  rw [Finset.card_image_of_injective _ hinj] at hcard
  exact hcard

lemma support_eq_one_of_card_eq_sum {α : Type*} [DecidableEq α] {m : α →₀ ℕ}
    (h : m.support.card = m.sum (fun _ k => k)) : ∀ x ∈ m.support, m x = 1 := by
  intro x hx
  change m.support.card = ∑ y ∈ m.support, m y at h
  have hsum : (∑ y ∈ m.support, 1) = ∑ y ∈ m.support, m y := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact h
  have := (Finset.sum_eq_sum_iff_of_le
    (f := fun _ => 1) (g := fun y => m y)
    (fun y hy => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy))).mp hsum x hx
  exact this.symm

lemma exists_perm_mapping_support_three (S : Finset (Fin 4)) (hS : S.card = 3) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i ∈ S, σ i = 0 ∨ σ i = 1 ∨ σ i = 2 := by
  classical
  have hcard : Fintype.card S ≤ Fintype.card (Fin 3) := by
    simpa [hS]
  obtain ⟨g'⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g : S → Fin 4 := fun x => Fin.castLE (by norm_num : 3 ≤ 4) (g' x)
  have hg : Function.Injective g := by
    intro x y h
    apply g'.injective
    exact Fin.castLE_injective (by norm_num : 3 ≤ 4) h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => (x : Fin 4)) g
    Subtype.val_injective hg
  refine ⟨σ, fun i hi => ?_⟩
  have hi' := hσ ⟨i, hi⟩
  change σ i = Fin.castLE (by norm_num : 3 ≤ 4) (g' ⟨i, hi⟩) at hi'
  have hlt : (σ i).val < 3 := by
    rw [hi']
    exact (g' ⟨i, hi⟩).isLt
  have hval : (σ i).val = 0 ∨ (σ i).val = 1 ∨ (σ i).val = 2 := by omega
  rcases hval with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

noncomputable def triple : Vars 4 →₀ ℕ :=
  Finsupp.single (some (Sum.inr (0 : Fin 4))) 1 +
    Finsupp.single (some (Sum.inr (1 : Fin 4))) 1 +
      Finsupp.single (some (Sum.inr (2 : Fin 4))) 1

lemma triple_support : triple.support =
    {some (Sum.inr (0 : Fin 4)), some (Sum.inr (1 : Fin 4)), some (Sum.inr (2 : Fin 4))} := by
  unfold triple
  rw [Finsupp.support_add_eq_union, Finsupp.support_add_eq_union]
  simp [Finsupp.support_single]

lemma triple_sum : triple.sum (fun _ k => k) = 3 := by
  change ∑ x ∈ triple.support, triple x = 3
  rw [triple_support]
  simp [triple, Finsupp.single_apply]

lemma triple_support_card : triple.support.card = 3 := by
  rw [triple_support]
  decide

lemma exists_perm_eq_triple {m : Vars 4 →₀ ℕ} (hsum : m.sum (fun _ k => k) = 3)
    (hS : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card) :
    ∃ σ : Equiv.Perm (Fin 4), m.mapDomain (permVars σ) = triple := by
  classical
  let S := Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)
  let dfun : Fin 4 → Vars 4 := fun i => some (Sum.inr i)
  have hdfuninj : Function.Injective dfun := by
    intro i j h
    exact Sum.inr.inj (Option.some.inj h)
  have hsup := support_card_le_sum (m := m)
  rw [hsum] at hsup
  have hSinj := dsupport_card_le_support m
  dsimp [S] at hSinj hS
  have hScard : S.card = 3 := by dsimp [S]; omega
  have hsupcard : m.support.card = 3 := by omega
  have hSsupp : S.image dfun ⊆ m.support := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
  have hSsuppcard : (S.image dfun).card = m.support.card := by
    rw [Finset.card_image_of_injective _ hdfuninj, hScard, hsupcard]
  have hSsupp' : S.image dfun = m.support :=
    Finset.eq_of_subset_of_card_le hSsupp hSsuppcard.ge
  obtain ⟨σ, hσ⟩ := exists_perm_mapping_support_three S hScard
  refine ⟨σ, ?_⟩
  have hmapsupp : (m.mapDomain (permVars σ)).support =
      (S.image dfun).image (permVars σ) := by
    rw [Finsupp.mapDomain_support_of_injective (permVars_bijective σ).1, ← hSsupp']
  have hmapsubset : (S.image dfun).image (permVars σ) ⊆ triple.support := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := hy
    have hcon := hσ i hi
    have : permVars σ (dfun i) = dfun (σ i) := rfl
    rw [this]
    rw [triple_support]
    rcases hcon with h | h | h
    · simp [dfun, h]
    · simp [dfun, h]
    · simp [dfun, h]
  have hmapcard : ((S.image dfun).image (permVars σ)).card = 3 := by
    rw [Finset.card_image_of_injective _ (permVars_bijective σ).1, hSsuppcard, hsupcard]
  have hmapsupp' : (m.mapDomain (permVars σ)).support = triple.support := by
    rw [hmapsupp]
    exact Finset.eq_of_subset_of_card_le hmapsubset (by rw [hmapcard, triple_support_card])
  have hmapsum : (m.mapDomain (permVars σ)).sum (fun _ k => k) = 3 := by
    rw [Finsupp.sum_mapDomain_index (fun b => rfl) (fun b _ _ => rfl)]
    exact hsum
  have hmapcard' : (m.mapDomain (permVars σ)).support.card = 3 := by
    rw [hmapsupp', triple_support_card]
  have hone := support_eq_one_of_card_eq_sum (m := m.mapDomain (permVars σ))
    (hmapcard'.trans hmapsum.symm)
  have htripleone := support_eq_one_of_card_eq_sum (m := triple)
    (triple_support_card.trans triple_sum.symm)
  ext v
  by_cases hv : v ∈ (m.mapDomain (permVars σ)).support
  · have hvt : v ∈ triple.support := hmapsupp' ▸ hv
    rw [hone v hv]
    exact (htripleone v hvt).symm
  · have hvt : v ∉ triple.support := fun h => hv (hmapsupp'.symm ▸ h)
    rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hvt]

lemma cubic_eq : cubic =
    d (0 : Fin 4) * d (1 : Fin 4) * d (2 : Fin 4) +
    d (0 : Fin 4) * d (1 : Fin 4) * d (3 : Fin 4) +
    d (0 : Fin 4) * d (2 : Fin 4) * d (3 : Fin 4) +
    d (1 : Fin 4) * d (2 : Fin 4) * d (3 : Fin 4) := by
  unfold cubic
  rw [MvPolynomial.esymm, show Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) =
      {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} from by decide]
  simp only [d, map_sum, map_prod, MvPolynomial.rename_X]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring_nf

lemma cubic_symmetric : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) cubic = cubic := by
  intro σ
  unfold cubic
  rw [MvPolynomial.rename_rename]
  have h : (permVars σ) ∘ (fun i : Fin 4 => (some (Sum.inr i) : Vars 4)) =
      (fun i : Fin 4 => (some (Sum.inr i) : Vars 4)) ∘ σ := rfl
  rw [h, ← MvPolynomial.rename_rename, MvPolynomial.rename_esymm]

lemma cubic_homogeneous : cubic.IsHomogeneous 3 := by
  rw [cubic_eq]
  have hX : ∀ i : Fin 4, (d i).IsHomogeneous 1 := fun i => MvPolynomial.isHomogeneous_X ℚ _
  have h012 : (d (0 : Fin 4) * d (1 : Fin 4) * d (2 : Fin 4)).IsHomogeneous 3 := by
    simpa using ((hX 0).mul (hX 1)).mul (hX 2)
  have h013 : (d (0 : Fin 4) * d (1 : Fin 4) * d (3 : Fin 4)).IsHomogeneous 3 := by
    simpa using ((hX 0).mul (hX 1)).mul (hX 3)
  have h023 : (d (0 : Fin 4) * d (2 : Fin 4) * d (3 : Fin 4)).IsHomogeneous 3 := by
    simpa using ((hX 0).mul (hX 2)).mul (hX 3)
  have h123 : (d (1 : Fin 4) * d (2 : Fin 4) * d (3 : Fin 4)).IsHomogeneous 3 := by
    simpa using ((hX 1).mul (hX 2)).mul (hX 3)
  exact ((h012.add h013).add h023).add h123

noncomputable def point3 : Vars 4 → ℚ
  | some (Sum.inr i) => if i = 3 then 0 else 1
  | _ => 0

lemma cubic_ne : cubic ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval point3) h
  simp [cubic_eq, point3, d] at this

lemma project_cubic : project cubic = 0 := by
  rw [cubic_eq]
  simp [project_eq, gproj, d]

lemma project_C_mul (c : ℚ) (P : Poly 4) : project (MvPolynomial.C c * P) = MvPolynomial.C c * project P := by
  rw [project_eq, project_eq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]

lemma project_sub (P Q : Poly 4) : project (P - Q) = project P - project Q := by
  rw [project_eq, project_eq, project_eq, MvPolynomial.eval₂_sub]

lemma project_add (P Q : Poly 4) : project (P + Q) = project P + project Q := by
  rw [project_eq, project_eq, project_eq, MvPolynomial.eval₂_add]

lemma cubic_totalDegree : cubic.totalDegree = 3 := cubic_homogeneous.totalDegree cubic_ne

lemma three_le_totalDegree_of_admissible_false {P : Poly 4} (hP : Admissible false P) :
    3 ≤ P.totalDegree := by
  by_contra hlt
  have hlt3 : P.totalDegree < 3 := Nat.lt_of_not_ge hlt
  have hproj : project P = 0 := by
    by_contra hprojne
    have hphom : (project P).IsHomogeneous P.totalDegree := isHomogeneous_project hP.2.2.1
    have hpdeg : (project P).totalDegree = P.totalDegree := hphom.totalDegree hprojne
    obtain ⟨H, hH⟩ := hP.2.2.2.1
    have hHne : H ≠ 0 := by
      intro hH0
      apply hprojne
      rw [hH, hH0, mul_zero]
    have hQdeg : Q.totalDegree = 4 := Q_hom.totalDegree Q_ne
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain Q_ne hHne
    rw [← hH, hQdeg, hpdeg] at hmul
    omega
  apply hP.1
  ext m
  by_cases hm : MvPolynomial.coeff m P = 0
  · rw [hm, MvPolynomial.coeff_zero]
  · have hw := hP.2.2.1 hm
    have hsum : m.sum (fun _ k => k) = P.totalDegree := by
      change Finsupp.weight (fun _ => 1) m = P.totalDegree at hw
      rw [← Finsupp.degree_eq_weight_one] at hw
      change ∑ x ∈ m.support, m x = P.totalDegree at hw
      exact hw
    have hcard := (dsupport_card_le_support m).trans (support_card_le_sum (m := m))
    rw [hsum] at hcard
    have h2 : (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card ≤ 2 := by omega
    rw [MvPolynomial.coeff_zero]
    exact coeff_eq_zero_of_project_eq_zero hP.2.1 hproj h2

lemma prod_three_d_eq_monomial {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    d i * d j * d k = MvPolynomial.monomial
      (Finsupp.single (some (Sum.inr i) : Vars 4) 1 +
        Finsupp.single (some (Sum.inr j) : Vars 4) 1 +
          Finsupp.single (some (Sum.inr k) : Vars 4) 1) (1 : ℚ) := by
  rw [MvPolynomial.monomial_eq]
  dsimp [Finsupp.prod]
  have hsupp : (Finsupp.single (some (Sum.inr i) : Vars 4) 1 +
        Finsupp.single (some (Sum.inr j) : Vars 4) 1 +
          Finsupp.single (some (Sum.inr k) : Vars 4) 1).support =
      {some (Sum.inr i), some (Sum.inr j), some (Sum.inr k)} := by
    rw [Finsupp.support_add_eq_union, Finsupp.support_add_eq_union]
    simp [Finsupp.support_single]
  rw [hsupp]
  simp [Finsupp.single_apply, d, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
  ring_nf

lemma triple013_ne : (Finsupp.single (some (Sum.inr (0 : Fin 4)) : Vars 4) 1 +
    Finsupp.single (some (Sum.inr (1 : Fin 4)) : Vars 4) 1 +
      Finsupp.single (some (Sum.inr (3 : Fin 4)) : Vars 4) 1) ≠ triple := by
  intro h
  have := Finsupp.ext_iff.mp h (some (Sum.inr (3 : Fin 4)))
  simp [triple] at this

lemma triple023_ne : (Finsupp.single (some (Sum.inr (0 : Fin 4)) : Vars 4) 1 +
    Finsupp.single (some (Sum.inr (2 : Fin 4)) : Vars 4) 1 +
      Finsupp.single (some (Sum.inr (3 : Fin 4)) : Vars 4) 1) ≠ triple := by
  intro h
  have := Finsupp.ext_iff.mp h (some (Sum.inr (3 : Fin 4)))
  simp [triple] at this

lemma triple123_ne : (Finsupp.single (some (Sum.inr (1 : Fin 4)) : Vars 4) 1 +
    Finsupp.single (some (Sum.inr (2 : Fin 4)) : Vars 4) 1 +
      Finsupp.single (some (Sum.inr (3 : Fin 4)) : Vars 4) 1) ≠ triple := by
  intro h
  have := Finsupp.ext_iff.mp h (some (Sum.inr (3 : Fin 4)))
  simp [triple] at this

lemma coeff_triple_cubic : MvPolynomial.coeff triple cubic = 1 := by
  rw [cubic_eq]
  rw [prod_three_d_eq_monomial (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  rw [prod_three_d_eq_monomial (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)]
  rw [prod_three_d_eq_monomial (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)]
  rw [prod_three_d_eq_monomial (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)]
  change MvPolynomial.coeff triple
    (MvPolynomial.monomial triple (1 : ℚ) + MvPolynomial.monomial _ (1 : ℚ) +
      MvPolynomial.monomial _ (1 : ℚ) + MvPolynomial.monomial _ (1 : ℚ)) = 1
  simp [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, triple013_ne, triple023_ne,
    triple123_ne]

lemma project_eq_zero_of_totalDegree_lt_four {P : Poly 4} (hP : Admissible false P)
    (hdeg : P.totalDegree < 4) : project P = 0 := by
  by_contra hprojne
  have hphom : (project P).IsHomogeneous P.totalDegree := isHomogeneous_project hP.2.2.1
  have hpdeg : (project P).totalDegree = P.totalDegree := hphom.totalDegree hprojne
  obtain ⟨H, hH⟩ := hP.2.2.2.1
  have hHne : H ≠ 0 := by
    intro hH0
    apply hprojne
    rw [hH, hH0, mul_zero]
  have hQdeg : Q.totalDegree = 4 := Q_hom.totalDegree Q_ne
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain Q_ne hHne
  rw [← hH, hQdeg, hpdeg] at hmul
  omega

lemma admissible_false_cubic : Admissible false cubic := by
  refine ⟨cubic_ne, cubic_symmetric, ?_, ?_, ?_⟩
  · exact cubic_totalDegree ▸ cubic_homogeneous
  · rw [project_cubic]
    exact dvd_zero Q
  · intro h
    cases h

lemma false_minimizer_degree_eq_three {P : Poly 4} (hP : IsMinimizer false P) :
    P.totalDegree = 3 := by
  have hle := hP.2 cubic admissible_false_cubic
  rw [cubic_totalDegree] at hle
  exact le_antisymm hle (three_le_totalDegree_of_admissible_false hP.1)

lemma false_minimizer_eq_C_mul_cubic {P : Poly 4} (hP : IsMinimizer false P) :
    ∃ c : ℚ, c ≠ 0 ∧ P = MvPolynomial.C c * cubic := by
  have hdeg := false_minimizer_degree_eq_three hP
  have hproj := project_eq_zero_of_totalDegree_lt_four hP.1 (by rw [hdeg]; norm_num)
  let c := MvPolynomial.coeff triple P
  have hPhom3 : P.IsHomogeneous 3 := hdeg ▸ hP.1.2.2.1
  have hRsym : ∀ σ : Equiv.Perm (Fin 4),
      MvPolynomial.rename (permVars σ) (P - MvPolynomial.C c * cubic) = P - MvPolynomial.C c * cubic := by
    intro σ
    rw [map_sub, map_mul, MvPolynomial.rename_C, hP.1.2.1 σ, cubic_symmetric σ]
  have hRhom : (P - MvPolynomial.C c * cubic).IsHomogeneous 3 :=
    hPhom3.sub (cubic_homogeneous.C_mul c)
  have hRproj : project (P - MvPolynomial.C c * cubic) = 0 := by
    rw [project_sub, hproj, project_C_mul, project_cubic, mul_zero, sub_zero]
  have hRcoeff : MvPolynomial.coeff triple (P - MvPolynomial.C c * cubic) = 0 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, coeff_triple_cubic, mul_one, sub_self]
  have hR0 : P - MvPolynomial.C c * cubic = 0 := by
    by_contra hRne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hRne
    have hcoeff := MvPolynomial.mem_support_iff.mp hm
    have hw := hRhom hcoeff
    have hsum : m.sum (fun _ k => k) = 3 := by
      change Finsupp.weight (fun _ => 1) m = 3 at hw
      rw [← Finsupp.degree_eq_weight_one] at hw
      change ∑ x ∈ m.support, m x = 3 at hw
      exact hw
    have hS : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card := by
      by_contra hSlt
      have h2 : (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card ≤ 2 := by omega
      exact hcoeff (coeff_eq_zero_of_project_eq_zero hRsym hRproj h2)
    obtain ⟨σ, hσ⟩ := exists_perm_eq_triple hsum hS
    have hperm := coeff_perm_of_symmetric hRsym σ m
    rw [hσ, hRcoeff] at hperm
    exact hcoeff hperm.symm
  have hPc : P = MvPolynomial.C c * cubic := sub_eq_zero.mp hR0
  refine ⟨c, ?_, hPc⟩
  intro hc0
  apply hP.1.1
  rw [hPc, hc0, MvPolynomial.C_0, zero_mul]

lemma isMinimizer_false_C_mul_cubic {c : ℚ} (hc : c ≠ 0) : IsMinimizer false (MvPolynomial.C c * cubic) := by
  have hne : MvPolynomial.C c * cubic ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc) cubic_ne
  have hhom : (MvPolynomial.C c * cubic).IsHomogeneous 3 := cubic_homogeneous.C_mul c
  have hdeg : (MvPolynomial.C c * cubic).totalDegree = 3 := hhom.totalDegree hne
  refine ⟨⟨hne, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ
    rw [map_mul, MvPolynomial.rename_C, cubic_symmetric σ]
  · exact hdeg ▸ hhom
  · rw [project_C_mul, project_cubic, mul_zero]
    exact dvd_zero Q
  · intro h
    cases h
  · intro F hF
    rw [hdeg]
    exact three_le_totalDegree_of_admissible_false hF

lemma permSum_C_mul (c : ℚ) (P : Poly 4) :
    permSum (MvPolynomial.C c * P) = MvPolynomial.C c * permSum P := by
  unfold permSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_mul, MvPolynomial.rename_C]

lemma exists_sexticRemainder_of_symmetric_homogeneous_degree_six_of_project_eq_zero
    {R : Poly 4} (hsym : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) R = R)
    (hhom : R.IsHomogeneous 6) (hproj : project R = 0) :
    ∃ a : SexticMonomial →₀ ℚ, sexticRemainder a = R := by
  classical
  have hprop : ∀ m ∈ R.support, m.sum (fun _ k => k) = 6 ∧
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card := by
    intro m hm
    have hcoeff := MvPolynomial.mem_support_iff.mp hm
    have hw := hhom hcoeff
    have hsum6 : m.sum (fun _ k => k) = 6 := by
      change Finsupp.weight (fun _ => 1) m = 6 at hw
      rw [← Finsupp.degree_eq_weight_one] at hw
      change ∑ x ∈ m.support, m x = 6 at hw
      exact hw
    refine ⟨hsum6, ?_⟩
    by_contra hlt
    have h2 : (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card ≤ 2 := by omega
    exact hcoeff (coeff_eq_zero_of_project_eq_zero hsym hproj h2)
  let toSextic : {m // m ∈ R.support} → SexticMonomial := fun m => ⟨m.1, hprop m.1 m.2⟩
  have hSinj : Function.Injective toSextic := by
    intro x y h
    dsimp [toSextic] at h
    exact Subtype.ext (congrArg (fun e : SexticMonomial => e.val) h)
  let S : Finset SexticMonomial := R.support.attach.image toSextic
  have hS : ∀ e : SexticMonomial, MvPolynomial.coeff e.val R / 24 ≠ 0 → e ∈ S := by
    intro e he
    have hcoeff : MvPolynomial.coeff e.val R ≠ 0 := by
      intro h0
      apply he
      rw [h0, zero_div]
    have hmem : e.val ∈ R.support := MvPolynomial.mem_support_iff.mpr hcoeff
    dsimp [S]
    apply Finset.mem_image.mpr
    refine ⟨⟨e.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  let a : SexticMonomial →₀ ℚ := Finsupp.onFinset S (fun e => MvPolynomial.coeff e.val R / 24) hS
  refine ⟨a, ?_⟩
  have hsum : sexticRemainder a = ∑ e ∈ S, permSum (MvPolynomial.monomial e.val (a e)) := by
    unfold sexticRemainder
    dsimp [a]
    apply Finsupp.sum_onFinset
    intro e he
    simp [MvPolynomial.monomial_zero, permSum]
  have hterm : ∀ e ∈ S, permSum (MvPolynomial.monomial e.val (a e)) =
      MvPolynomial.C (1 / 24) * permSum (MvPolynomial.monomial e.val (MvPolynomial.coeff e.val R)) := by
    intro e he
    have hae : a e = MvPolynomial.coeff e.val R / 24 := rfl
    rw [hae]
    have hdiv : MvPolynomial.coeff e.val R / 24 = (1 / 24) * MvPolynomial.coeff e.val R := by ring
    rw [hdiv, ← MvPolynomial.C_mul_monomial, permSum_C_mul]
  have hsum2 : ∑ e ∈ S, permSum (MvPolynomial.monomial e.val (a e)) =
      MvPolynomial.C (1 / 24) * ∑ e ∈ S, permSum (MvPolynomial.monomial e.val (MvPolynomial.coeff e.val R)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    exact hterm e he
  have hsupport : ∑ e ∈ S, MvPolynomial.monomial e.val (MvPolynomial.coeff e.val R) = R := by
    dsimp [S]
    rw [Finset.sum_image hSinj.injOn]
    have hattach : (∑ m ∈ R.support.attach, MvPolynomial.monomial (toSextic m).val (MvPolynomial.coeff (toSextic m).val R)) =
        ∑ m ∈ R.support.attach, MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 R) := rfl
    rw [hattach, Finset.sum_attach R.support (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m R))]
    exact MvPolynomial.support_sum_monomial_coeff R
  have hinner : ∑ e ∈ S, permSum (MvPolynomial.monomial e.val (MvPolynomial.coeff e.val R)) =
      ∑ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) R := by
    unfold permSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← map_sum, hsupport]
  have hsumσ : ∑ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) R =
      ∑ σ : Equiv.Perm (Fin 4), R := by
    apply Finset.sum_congr rfl
    intro σ _
    exact hsym σ
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    simp [Fintype.card_perm, Nat.factorial]
  have hsumR : ∑ σ : Equiv.Perm (Fin 4), R = (24 : ℕ) • R := by
    rw [Finset.sum_const, hcard]
  rw [hsum, hsum2, hinner, hsumσ, hsumR]
  rw [← Nat.cast_smul_eq_nsmul (R := ℚ) 24 R, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
    ← MvPolynomial.C_mul]
  norm_num

noncomputable def P0 : Poly 4 := d (0 : Fin 4) * d (1 : Fin 4) * quartic (d (0 : Fin 4)) (d (1 : Fin 4))

lemma proj_P0 : project P0 = d (0 : Fin 2) * d (1 : Fin 2) * Q := by
  unfold P0 Q
  simp [project_eq, gproj, quartic, r, s, d]

def sw01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def sw23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma proj_rename_sw23_P0 : project (MvPolynomial.rename (permVars sw23) P0) = project P0 := by
  unfold P0 quartic
  have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
  have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  simp [project_eq, gproj, r, s, d, permVars, sw23, h0, h1, h2, h3, MvPolynomial.rename_X, MvPolynomial.eval₂_rename]
  ring

lemma proj_rename_sw01_P0 : project (MvPolynomial.rename (permVars sw01) P0) = project P0 := by
  unfold P0 quartic
  have h0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [project_eq, gproj, r, s, d, permVars, sw01, h0, h1, h2, h3, MvPolynomial.rename_X,
    MvPolynomial.eval₂_rename]
  ring

lemma proj_rename_sw01_sw23_P0 :
    project (MvPolynomial.rename (permVars (sw01 * sw23)) P0) = project P0 := by
  unfold P0 quartic
  have h01_0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h01_1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h01_2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h01_3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have h23_0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have h23_1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have h23_2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
  have h23_3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have h0 : (sw01 * sw23) 0 = 1 := by decide
  have h1 : (sw01 * sw23) 1 = 0 := by decide
  have h2 : (sw01 * sw23) 2 = 3 := by decide
  have h3 : (sw01 * sw23) 3 = 2 := by decide
  simp [project_eq, gproj, r, s, d, permVars, sw01, sw23, h0, h1, h2, h3, h01_0, h01_1, h01_2,
    h01_3, h23_0, h23_1, h23_2, h23_3, MvPolynomial.rename_X, MvPolynomial.eval₂_rename]
  ring

lemma project_mul (P Q : Poly 4) : project (P * Q) = project P * project Q := by
  rw [project_eq, project_eq, project_eq, MvPolynomial.eval₂_mul]

lemma project_d (i : Fin 4) : project (d i) =
    (if i = 0 then d (0 : Fin 2) else if i = 1 then d (1 : Fin 2) else 0) := by
  rw [project_eq]
  simp [gproj, d]

lemma rename_d (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    MvPolynomial.rename (permVars σ) (d i) = d (σ i) := by
  simp [d, permVars]

lemma proj_rename_of_not_relevant {σ : Equiv.Perm (Fin 4)} (hσ : ¬ (σ 0 < 2 ∧ σ 1 < 2)) :
    project (MvPolynomial.rename (permVars σ) P0) = 0 := by
  unfold P0
  rw [map_mul, map_mul, project_mul, project_mul, rename_d, rename_d, project_d, project_d]
  have hcases : ¬ σ 0 < 2 ∨ ¬ σ 1 < 2 := not_and_or.mp hσ
  rcases hcases with h | h
  · have h2 : 2 ≤ (σ 0).val := Nat.le_of_not_lt h
    have hne0 : σ 0 ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hne1 : σ 0 ≠ 1 := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    simp [hne0, hne1]
  · have h2 : 2 ≤ (σ 1).val := Nat.le_of_not_lt h
    have hne0 : σ 1 ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hne1 : σ 1 ≠ 1 := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    simp [hne0, hne1]

lemma relevant_filter :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 < 2 ∧ σ 1 < 2) =
      {1, sw01, sw23, sw01 * sw23} := by
  decide

lemma permVars_one : permVars (1 : Equiv.Perm (Fin 4)) = id := by
  funext x
  cases x with
  | none => rfl
  | some x => cases x with
    | inl i => rfl
    | inr i => rfl

lemma project_sextic : project sextic = d (0 : Fin 2) * d (1 : Fin 2) * Q := by
  unfold sextic
  rw [project_C_mul]
  change MvPolynomial.C (1 / 4) * project (permSum P0) = d (0 : Fin 2) * d (1 : Fin 2) * Q
  have hpermSum : project (permSum P0) =
      ∑ σ : Equiv.Perm (Fin 4), project (MvPolynomial.rename (permVars σ) P0) := by
    unfold permSum
    rw [project_eq, MvPolynomial.eval₂_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [project_eq]
  rw [hpermSum]
  have hfilter : ∑ σ : Equiv.Perm (Fin 4), project (MvPolynomial.rename (permVars σ) P0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 < 2 ∧ σ 1 < 2),
        project (MvPolynomial.rename (permVars σ) P0) := by
    apply Eq.symm
    apply Finset.sum_filter_of_ne
    intro σ _ hne
    by_contra hnot
    exact hne (proj_rename_of_not_relevant hnot)
  rw [hfilter, relevant_filter]
  have h1 : project (MvPolynomial.rename (permVars (1 : Equiv.Perm (Fin 4))) P0) = project P0 := by
    rw [permVars_one, MvPolynomial.rename_id_apply]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, proj_rename_sw01_P0, proj_rename_sw23_P0, proj_rename_sw01_sw23_P0]
  rw [proj_P0]
  -- C (1/4) * (d*d*Q + (d*d*Q + (d*d*Q + d*d*Q))) = d*d*Q
  have hcalc : (d (0 : Fin 2) * d (1 : Fin 2) * Q + (d (0 : Fin 2) * d (1 : Fin 2) * Q +
      (d (0 : Fin 2) * d (1 : Fin 2) * Q + d (0 : Fin 2) * d (1 : Fin 2) * Q))) =
      4 * (d (0 : Fin 2) * d (1 : Fin 2) * Q) := by ring
  rw [hcalc]
  change MvPolynomial.C (1 / 4) * (MvPolynomial.C (4 : ℚ) * (d (0 : Fin 2) * d (1 : Fin 2) * Q)) =
    d (0 : Fin 2) * d (1 : Fin 2) * Q
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  norm_num

lemma permVars_mul (σ τ : Equiv.Perm (Fin 4)) : permVars (σ * τ) = permVars σ ∘ permVars τ := by
  funext x
  cases x with
  | none => rfl
  | some x => cases x with
    | inl i => rfl
    | inr i => rfl

lemma permSum_symmetric (P : Poly 4) (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial.rename (permVars σ) (permSum P) = permSum P := by
  unfold permSum
  rw [map_sum]
  have h : (∑ τ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) (MvPolynomial.rename (permVars τ) P)) =
      ∑ τ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars (σ * τ)) P := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [MvPolynomial.rename_rename, ← permVars_mul]
  rw [h]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin 4) => MvPolynomial.rename (permVars τ) P)

lemma project_zero : project (0 : Poly 4) = 0 := by
  rw [project_eq, MvPolynomial.eval₂_zero]

lemma P0_homogeneous : P0.IsHomogeneous 6 := by
  unfold P0
  have hd0 : (d (0 : Fin 4)).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ _
  have hd1 : (d (1 : Fin 4)).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ _
  have hq : (quartic (d (0 : Fin 4)) (d (1 : Fin 4))).IsHomogeneous 4 := quartic_hom hd0 hd1
  simpa using ((hd0.mul hd1).mul hq)

lemma sextic_symmetric : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) sextic = sextic := by
  intro σ
  unfold sextic
  change MvPolynomial.rename (permVars σ) (MvPolynomial.C (1 / 4) * permSum P0) =
    MvPolynomial.C (1 / 4) * permSum P0
  rw [map_mul, MvPolynomial.rename_C, permSum_symmetric P0 σ]

lemma sextic_homogeneous : sextic.IsHomogeneous 6 := by
  unfold sextic
  change (MvPolynomial.C (1 / 4) * permSum P0).IsHomogeneous 6
  apply MvPolynomial.IsHomogeneous.C_mul
  unfold permSum
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  exact P0_homogeneous.rename_isHomogeneous

lemma sextic_ne : sextic ≠ 0 := by
  intro h
  have := congrArg project h
  rw [project_sextic, project_zero] at this
  exact (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) Q_ne) this

lemma sextic_totalDegree : sextic.totalDegree = 6 := sextic_homogeneous.totalDegree sextic_ne

lemma admissible_true_sextic : Admissible true sextic := by
  refine ⟨sextic_ne, sextic_symmetric, ?_, ?_, ?_⟩
  · exact sextic_totalDegree ▸ sextic_homogeneous
  · rw [project_sextic]
    exact dvd_mul_left Q (d (0 : Fin 2) * d (1 : Fin 2))
  · intro _
    rw [project_sextic]
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) Q_ne

def sperm (σ : Equiv.Perm (Fin 4)) : Vars 2 → Vars 2
  | none => none
  | some (Sum.inl i) => some (Sum.inl (σ i))
  | some (Sum.inr j) => some (Sum.inr j)

lemma sperm_bijective (σ : Equiv.Perm (Fin 4)) : Function.Bijective (sperm σ) := by
  constructor
  · intro x y h
    cases x with
    | none => cases y with
      | none => rfl
      | some y => cases y with
        | inl i => simp [sperm] at h
        | inr j => simp [sperm] at h
    | some x => cases x with
      | inl i => cases y with
        | none => simp [sperm] at h
        | some y => cases y with
          | inl k => simp [sperm] at h; exact congrArg (fun z => some (Sum.inl z)) h
          | inr j => simp [sperm] at h
      | inr j => cases y with
        | none => simp [sperm] at h
        | some y => cases y with
          | inl i => simp [sperm] at h
          | inr k => simp [sperm] at h; exact congrArg (fun z => some (Sum.inr z)) h
  · intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some y => cases y with
      | inl i => exact ⟨some (Sum.inl (σ.symm i)), by simp [sperm]⟩
      | inr j => exact ⟨some (Sum.inr j), rfl⟩

lemma lift_mapDomain_permVars_sperm (σ : Equiv.Perm (Fin 4)) {m : Vars 2 →₀ ℕ}
    (hm : ∀ x ∈ m.support, permVars σ (liftVar x) = liftVar (sperm σ x)) :
    (lift m).mapDomain (permVars σ) = lift (m.mapDomain (sperm σ)) := by
  unfold lift
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro x hx
  exact hm x hx

lemma permVars_liftVar_sperm_of (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) (v : Vars 2)
    (hv : v = some (Sum.inr 0) ∨ ∀ j : Fin 2, v ≠ some (Sum.inr j)) :
    permVars σ (liftVar v) = liftVar (sperm σ v) := by
  rcases hv with h | h
  · subst h
    simp [liftVar, sperm, permVars, hσ]
  · cases v with
    | none => rfl
    | some v => cases v with
      | inl i => rfl
      | inr j => exact absurd rfl (h j)

lemma permVars_liftVar_sperm_dfree (σ : Equiv.Perm (Fin 4)) (v : Vars 2)
    (hv : ∀ j : Fin 2, v ≠ some (Sum.inr j)) :
    permVars σ (liftVar v) = liftVar (sperm σ v) := by
  cases v with
  | none => rfl
  | some v => cases v with
    | inl i => rfl
    | inr j => exact absurd rfl (hv j)

lemma weight_wd_dfree {m : Vars 2 →₀ ℕ} (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    Finsupp.weight wd m = 0 := by
  rw [Finsupp.weight_apply]
  apply Finset.sum_eq_zero
  intro x hx
  cases x with
  | none => simp [wd]
  | some x => cases x with
    | inl i => simp [wd]
    | inr j =>
      exfalso
      exact (Finsupp.mem_support_iff.mp hx) (hm j)

lemma weight_wd_single_d0_add {m : Vars 2 →₀ ℕ} (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    Finsupp.weight wd (Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 + m) = 1 := by
  rw [map_add, Finsupp.weight_single, weight_wd_dfree hm]
  simp [wd]

lemma weight_wd_single_d0_two_add {m : Vars 2 →₀ ℕ} (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    Finsupp.weight wd (Finsupp.single (some (Sum.inr (0 : Fin 2))) 2 + m) = 2 := by
  rw [map_add, Finsupp.weight_single, weight_wd_dfree hm]
  simp [wd]

lemma weight_wd_single_d1_two_add {m : Vars 2 →₀ ℕ} (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    Finsupp.weight wd (Finsupp.single (some (Sum.inr (1 : Fin 2))) 2 + m) = 2 := by
  rw [map_add, Finsupp.weight_single, weight_wd_dfree hm]
  simp [wd]

lemma weight_wd_mapDomain_sperm (σ : Equiv.Perm (Fin 4)) (m : Vars 2 →₀ ℕ) :
    Finsupp.weight wd (m.mapDomain (sperm σ)) = Finsupp.weight wd m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index_inj (sperm_bijective σ).1]
  apply Finsupp.sum_congr
  intro x hx
  cases x with
  | none => rfl
  | some x => cases x with
    | inl i => rfl
    | inr j => rfl

lemma dfree_of_weight_wd_eq_zero {m : Vars 2 →₀ ℕ} (h : Finsupp.weight wd m = 0) :
    ∀ j : Fin 2, m (some (Sum.inr j)) = 0 := by
  intro j
  by_contra hne
  have hmem : some (Sum.inr j) ∈ m.support := Finsupp.mem_support_iff.mpr hne
  have hle := Finset.single_le_sum (f := fun i => m i • wd i) (s := m.support)
    (fun i _ => Nat.zero_le _) hmem
  rw [Finsupp.weight_apply] at h
  have hpos : 0 < m (some (Sum.inr j)) := Nat.pos_of_ne_zero hne
  have : 0 < m (some (Sum.inr j)) • wd (some (Sum.inr j)) := by
    simp [wd, hpos]
  exact (not_lt_of_ge (le_trans hle (le_of_eq h))) this

lemma coeff_project_rename_sperm {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (σ : Equiv.Perm (Fin 4)) {m : Vars 2 →₀ ℕ} (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    MvPolynomial.coeff (m.mapDomain (sperm σ)) (project P) = MvPolynomial.coeff m (project P) := by
  apply coeff_project_perm hP σ
  apply lift_mapDomain_permVars_sperm
  intro x hx
  apply permVars_liftVar_sperm_dfree
  intro j hxj
  subst hxj
  exact (Finsupp.mem_support_iff.mp hx) (hm j)

lemma rename_sperm_wc0_project {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial.rename (sperm σ)
        (MvPolynomial.weightedHomogeneousComponent wd 0 (project P)) =
      MvPolynomial.weightedHomogeneousComponent wd 0 (project P) := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective (sperm_bijective σ).2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ (sperm_bijective σ).1]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [weight_wd_mapDomain_sperm]
  by_cases hw : Finsupp.weight wd m0 = 0
  · rw [if_pos hw, if_pos hw]
    exact (coeff_project_rename_sperm hP σ (dfree_of_weight_wd_eq_zero hw)).symm
  · rw [if_neg hw, if_neg hw]

noncomputable def bform (A : Finset (Fin 4)) : Poly 2 :=
  r 2 + ∑ i, (if i ∈ A then s 2 i else - s 2 i)

lemma coeff_r_bform (A : Finset (Fin 4)) :
    MvPolynomial.coeff (Finsupp.single none 1) (bform A) = 1 := by
  unfold bform
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      MvPolynomial.coeff (Finsupp.single none 1) (if i ∈ A then s 2 i else - s 2 i) = 0 := by
    intro i hi
    by_cases hA : i ∈ A
    · simp [hA, s, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
    · simp [hA, s, MvPolynomial.coeff_neg, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
  rw [Finset.sum_eq_zero h]
  simp [r, MvPolynomial.coeff_X]


lemma coeff_s_bform (A : Finset (Fin 4)) (i : Fin 4) :
    MvPolynomial.coeff (Finsupp.single (some (Sum.inl i)) 1) (bform A) =
      if i ∈ A then 1 else -1 := by
  unfold bform
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  have hr : MvPolynomial.coeff (Finsupp.single (some (Sum.inl i)) 1) (r 2) = 0 := by
    simp [r, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
  rw [hr, zero_add]
  rw [Finset.sum_eq_single i]
  · by_cases hA : i ∈ A
    · simp [hA, s, MvPolynomial.coeff_X]
    · simp [hA, s, MvPolynomial.coeff_neg, MvPolynomial.coeff_X]
  · intro j hj hne
    by_cases hA : j ∈ A
    · simp [hA, s, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hne]
    · simp [hA, s, MvPolynomial.coeff_neg, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma bform_homogeneous (A : Finset (Fin 4)) : (bform A).IsHomogeneous 1 := by
  unfold bform r
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.isHomogeneous_X ℚ none) ?_
  refine Finset.sum_induction _ (fun p : Poly 2 => p.IsHomogeneous 1) ?_ ?_ ?_
  · intro p q hp hq
    exact hp.add hq
  · exact MvPolynomial.isHomogeneous_zero (Vars 2) ℚ 1
  · intro i hi
    by_cases hA : i ∈ A
    · simp [hA, s, MvPolynomial.isHomogeneous_X]
    · simp [hA, s, MvPolynomial.IsHomogeneous.neg, MvPolynomial.isHomogeneous_X]


lemma bform_ne (A : Finset (Fin 4)) : bform A ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single none 1)) h
  simp [coeff_r_bform A] at this

lemma bform_totalDegree (A : Finset (Fin 4)) : (bform A).totalDegree = 1 :=
  (bform_homogeneous A).totalDegree (bform_ne A)

lemma bform_irreducible (A : Finset (Fin 4)) : Irreducible (bform A) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (bform_totalDegree A)
  intro x hx
  exact isUnit_of_dvd_one (by simpa [coeff_r_bform A] using hx (Finsupp.single none 1))

lemma bform_injective : Function.Injective bform := by
  intro A B h
  ext i
  have := congrArg (MvPolynomial.coeff (Finsupp.single (some (Sum.inl i)) 1)) h
  rw [coeff_s_bform, coeff_s_bform] at this
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp [hA, hB]
  · simp [hA, hB] at this
    norm_num at this
  · simp [hA, hB] at this
    norm_num at this
  · simp [hA, hB]

lemma not_bform_dvd_of_ne {A B : Finset (Fin 4)} (hAB : A ≠ B) : ¬ bform A ∣ bform B := by
  intro hdvd
  obtain ⟨C, hC⟩ := hdvd
  have hCne : C ≠ 0 := by
    intro h
    exact bform_ne B (by rw [hC, h, mul_zero])
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain (bform_ne A) hCne
  rw [← hC, bform_totalDegree A, bform_totalDegree B] at hdeg
  have hCdeg : C.totalDegree = 0 := by omega
  let c := C.coeff 0
  have hc : C = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hCdeg
  have hr : MvPolynomial.coeff (Finsupp.single none 1) (bform B) =
      MvPolynomial.coeff (Finsupp.single none 1) (bform A * C) := by rw [hC]
  rw [hc, mul_comm, MvPolynomial.coeff_C_mul, coeff_r_bform, coeff_r_bform] at hr
  -- hr : 1 = c * 1
  have hc1 : c = 1 := by simpa using hr.symm
  apply hAB
  apply bform_injective
  rw [hC, hc, hc1, MvPolynomial.C_1, mul_one]

lemma isRelPrime_bform_of_ne {A B : Finset (Fin 4)} (hAB : A ≠ B) :
    IsRelPrime (bform A) (bform B) := by
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (bform_ne A)]
  intro d hdA hdB hdprime
  have hAprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (bform_irreducible A)
  have hassoc := hdprime.associated_of_dvd hAprime hdA
  exact not_bform_dvd_of_ne hAB (hassoc.symm.dvd.trans hdB)

lemma prod_bform_dvd_of_forall_dvd {S : Finset (Finset (Fin 4))} {F : Poly 2}
    (hS : ∀ A ∈ S, bform A ∣ F) : (∏ A ∈ S, bform A) ∣ F := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert A S hAS ih =>
    rw [Finset.prod_insert hAS]
    apply IsRelPrime.mul_dvd _ (hS A (Finset.mem_insert_self A S))
      (ih (fun B hB => hS B (Finset.mem_insert_of_mem hB)))
    apply IsRelPrime.prod_right
    intro B hB
    exact isRelPrime_bform_of_ne (fun h => hAS (h ▸ hB))

lemma totalDegree_prod_bform (S : Finset (Finset (Fin 4))) :
    (∏ A ∈ S, bform A).totalDegree = S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert A S hAS ih =>
    rw [Finset.prod_insert hAS,
      MvPolynomial.totalDegree_mul_of_isDomain (bform_ne A)
        (Finset.prod_ne_zero_iff.mpr (fun B _ => bform_ne B)),
      bform_totalDegree A, ih, Finset.card_insert_of_notMem hAS]
    omega

lemma rename_sperm_bform (σ : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)) :
    MvPolynomial.rename (sperm σ) (bform A) = bform (A.image σ) := by
  unfold bform
  rw [map_add, map_sum]
  congr 1
  · simp [r, MvPolynomial.rename_X, sperm]
  · symm
    rw [← Equiv.sum_comp σ (fun j => if j ∈ A.image σ then s 2 j else - s 2 j)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hA : i ∈ A
    · have hmem : σ i ∈ A.image σ := Finset.mem_image.mpr ⟨i, hA, rfl⟩
      simp [hA, hmem, s, MvPolynomial.rename_X, sperm]
    · have hmem : σ i ∉ A.image σ := by
        intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
        exact hA (σ.injective hji ▸ hj)
      simp [hA, hmem, s, MvPolynomial.rename_X, sperm]

def pair01 : Finset (Fin 4) := {0, 1}

def pairOrbit : Finset (Finset (Fin 4)) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin 4) => pair01.image σ)

lemma pairOrbit_card : pairOrbit.card = 6 := by decide

lemma eq_zero_of_rename_sperm_invariant_of_bform_dvd {F : Poly 2}
    (hFsym : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (sperm σ) F = F)
    (hFdeg : F.totalDegree < 6) (hA : bform pair01 ∣ F) : F = 0 := by
  by_contra hFne
  have hall : ∀ B ∈ pairOrbit, bform B ∣ F := by
    intro B hB
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hB
    have := map_dvd (MvPolynomial.rename (sperm σ)) hA
    rwa [rename_sperm_bform, hFsym σ] at this
  have hprod := prod_bform_dvd_of_forall_dvd hall
  have hdegle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprod hFne
  rw [totalDegree_prod_bform, pairOrbit_card] at hdegle
  omega

lemma bform_pair01 : bform pair01 = lb := by
  unfold bform lb pair01
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]
  simp
  ring

lemma isHomogeneous_weightedHomogeneousComponent {σ : Type*} [DecidableEq σ] {w : σ → ℕ}
    {F : MvPolynomial σ ℚ} {k q : ℕ} (hF : F.IsHomogeneous k) :
    (MvPolynomial.weightedHomogeneousComponent w q F).IsHomogeneous k := by
  intro m hm
  have hsupp : m ∈ (MvPolynomial.weightedHomogeneousComponent w q F).support :=
    MvPolynomial.mem_support_iff.mpr hm
  rw [MvPolynomial.support_weightedHomogeneousComponent] at hsupp
  exact hF (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hsupp).1)


lemma totalDegree_le_of_isHomogeneous {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ ℚ} {k : ℕ}
    (hF : F.IsHomogeneous k) : F.totalDegree ≤ k := by
  by_cases h : F = 0
  · simp [h]
  · exact le_of_eq (hF.totalDegree h)

lemma la_eq_r_sub_sum : la = r 2 - ∑ i, s 2 i := by
  unfold la
  rw [Fin.sum_univ_four]
  ring

lemma rename_sperm_la (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial.rename (sperm σ) la = la := by
  rw [la_eq_r_sub_sum, map_sub, map_sum]
  congr 1
  · simp [r, MvPolynomial.rename_X, sperm]
  · rw [show (∑ x, MvPolynomial.rename (sperm σ) (s 2 x)) = ∑ x, s 2 (σ x) by
        apply Finset.sum_congr rfl
        intro x hx
        simp [s, MvPolynomial.rename_X, sperm]]
    exact Equiv.sum_comp σ (fun i => s 2 i)

lemma bform_empty : bform ∅ = la := by
  unfold bform la
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]
  simp
  ring

lemma la_ne : la ≠ 0 := by
  rw [← bform_empty]
  exact bform_ne ∅

lemma la_totalDegree : la.totalDegree = 1 := by
  rw [← bform_empty]
  exact bform_totalDegree ∅

lemma rename_sperm_cancel {σ : Equiv.Perm (Fin 4)} {A G : Poly 2}
    (hAinv : MvPolynomial.rename (sperm σ) A = A) (hAne : A ≠ 0)
    (h : MvPolynomial.rename (sperm σ) (A * G) = A * G) :
    MvPolynomial.rename (sperm σ) G = G := by
  rw [map_mul, hAinv] at h
  exact mul_left_cancel₀ hAne h

lemma lc_ne : lc ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single none 1)) h
  simp [lc, r, s, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
    Finsupp.single_eq_single_iff] at this

lemma le_ne : le ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single none 1)) h
  simp [le, r, s, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
    Finsupp.single_eq_single_iff] at this

lemma lb_ne : lb ≠ 0 := by
  rw [← bform_pair01]
  exact bform_ne pair01

lemma wc0_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hPhom : P.IsHomogeneous 6) (hproj : project P = Q * H) :
    MvPolynomial.weightedHomogeneousComponent wd 0 H = 0 := by
  let F0 := MvPolynomial.weightedHomogeneousComponent wd 0 (project P)
  let H0 := MvPolynomial.weightedHomogeneousComponent wd 0 H
  let G := lb * lc * le * H0
  have hF0eq : F0 = la * G := by
    have h := wc0_Q_mul H
    rw [← hproj] at h
    dsimp [F0, G, H0]
    rw [h]
    unfold Q0
    ring
  have hF0sym : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (sperm σ) F0 = F0 :=
    rename_sperm_wc0_project hPsymm
  have hGsym : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (sperm σ) G = G := by
    intro σ
    apply rename_sperm_cancel (rename_sperm_la σ) la_ne
    rw [← hF0eq]
    exact hF0sym σ
  have hF0hom : F0.IsHomogeneous 6 :=
    isHomogeneous_weightedHomogeneousComponent (isHomogeneous_project hPhom)
  have hF0deg : F0.totalDegree ≤ 6 := totalDegree_le_of_isHomogeneous hF0hom
  have hGdeg : G.totalDegree < 6 := by
    by_cases hG : G = 0
    · simp [hG]
    · have hF0ne : F0 ≠ 0 := by
        intro h
        exact hG (mul_eq_zero.mp (hF0eq.symm.trans h) |>.resolve_left la_ne)
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain la_ne hG
      rw [← hF0eq, la_totalDegree] at hmul
      omega
  have hlbdvd : bform pair01 ∣ G := by
    rw [bform_pair01]
    exact ⟨lc * le * H0, by dsimp [G]; ring⟩
  have hG0 : G = 0 := eq_zero_of_rename_sperm_invariant_of_bform_dvd hGsym hGdeg hlbdvd
  dsimp [G] at hG0
  simp only [mul_eq_zero, lb_ne, lc_ne, le_ne, false_or] at hG0
  exact hG0

lemma wc0_pderiv_d0_commute (F : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd 0
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) F) =
      MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 1 F) := by
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_weightedHomogeneousComponent]
  have hwt : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) =
      Finsupp.weight wd m + 1 := by
    rw [map_add, Finsupp.weight_single]
    simp [wd]
  by_cases hw : Finsupp.weight wd m = 0
  · have hw1 : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) = 1 := by
      rw [hwt, hw]
    rw [if_pos hw, if_pos hw1]
  · have hw1 : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) ≠ 1 := by
      rw [hwt]
      omega
    rw [if_neg hw, if_neg hw1]
    simp

lemma coeff_project_rename_sperm_d0 {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) {m : Vars 2 →₀ ℕ}
    (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0) :
    MvPolynomial.coeff ((m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1).mapDomain (sperm σ))
        (project P) =
      MvPolynomial.coeff (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) (project P) := by
  apply coeff_project_perm hP σ
  apply lift_mapDomain_permVars_sperm
  intro x hx
  apply permVars_liftVar_sperm_of σ hσ x
  have hsub := Finsupp.support_add hx
  rcases Finset.mem_union.mp hsub with h | h
  · exact Or.inr (fun j hxj => (Finsupp.mem_support_iff.mp h) (hxj.symm ▸ hm j))
  · have h' : x ∈ ({some (Sum.inr (0 : Fin 2))} : Finset (Vars 2)) := by
      simpa [Finsupp.support_single _ (by norm_num : (1 : ℕ) ≠ 0)] using h
    exact Or.inl (Finset.mem_singleton.mp h')

lemma rename_sperm_wc0_pderiv_d0_project {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ)
        (MvPolynomial.weightedHomogeneousComponent wd 0
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) (project P))) =
      MvPolynomial.weightedHomogeneousComponent wd 0
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) (project P)) := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective (sperm_bijective σ).2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ (sperm_bijective σ).1]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [weight_wd_mapDomain_sperm]
  by_cases hw : Finsupp.weight wd m0 = 0
  · rw [if_pos hw, if_pos hw]
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have hd0 : m0 (some (Sum.inr (0 : Fin 2))) = 0 := dfree_of_weight_wd_eq_zero hw 0
    have hd0' : (m0.mapDomain (sperm σ)) (some (Sum.inr (0 : Fin 2))) = 0 := by
      have h := Finsupp.mapDomain_apply (sperm_bijective σ).1 m0 (some (Sum.inr (0 : Fin 2)))
      simpa [sperm] using h.trans hd0
    have hmap : (m0.mapDomain (sperm σ)) + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 =
        (m0 + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1).mapDomain (sperm σ) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rfl
    rw [hmap]
    have hcoeff := coeff_project_rename_sperm_d0 hP hσ (dfree_of_weight_wd_eq_zero hw)
    rw [hd0, hd0']
    simpa using hcoeff.symm
  · rw [if_neg hw, if_neg hw]

lemma pderiv_d0_la : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) la = 0 := by
  simp [la, r, s, map_sub, MvPolynomial.pderiv_X_of_ne]

lemma pderiv_d0_lb : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) lb = 0 := by
  simp [lb, r, s, map_add, map_sub, MvPolynomial.pderiv_X_of_ne]

lemma pderiv_d0_lc : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) lc = 0 := by
  simp [lc, r, s, map_add, map_sub, MvPolynomial.pderiv_X_of_ne]

lemma pderiv_d0_le : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) le = 0 := by
  simp [le, r, s, map_add, map_sub, MvPolynomial.pderiv_X_of_ne]

lemma pderiv_d0_Q0 : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) Q0 = 0 := by
  unfold Q0
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    pderiv_d0_la, pderiv_d0_lb, pderiv_d0_lc, pderiv_d0_le]
  ring

lemma rename_sperm_Q0_pderiv_d0_wc1_H_of_symmetric {P : Poly 4} {H : Poly 2}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hproj : project P = Q * H) {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ)
        (Q0 * MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.weightedHomogeneousComponent wd 1 H)) =
      Q0 * MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 1 H) := by
  have hinv := rename_sperm_wc0_pderiv_d0_project hP hσ
  rw [hproj, wc0_pderiv_d0_commute, wc1_Q_mul, MvPolynomial.pderiv_mul, pderiv_d0_Q0] at hinv
  simpa using hinv

lemma eq_zero_of_rename_sperm_invariant_of_bform_dvd_orbit {F : Poly 2}
    {G : Finset (Equiv.Perm (Fin 4))} {As S : Finset (Finset (Fin 4))}
    (hFsym : ∀ σ ∈ G, MvPolynomial.rename (sperm σ) F = F)
    (hFdeg : F.totalDegree < S.card)
    (hbase : ∀ A ∈ As, bform A ∣ F)
    (hS : ∀ B ∈ S, ∃ A ∈ As, ∃ σ ∈ G, B = A.image σ) : F = 0 := by
  by_contra hFne
  have hall : ∀ B ∈ S, bform B ∣ F := by
    intro B hB
    obtain ⟨A, hA, σ, hσ, rfl⟩ := hS B hB
    have := map_dvd (MvPolynomial.rename (sperm σ)) (hbase A hA)
    rwa [rename_sperm_bform, hFsym σ hσ] at this
  have hprod := prod_bform_dvd_of_forall_dvd hall
  have hdegle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprod hFne
  rw [totalDegree_prod_bform] at hdegle
  omega

def G0 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0)

def triple023 : Finset (Fin 4) := {0, 2, 3}

def pairOrbit0 : Finset (Finset (Fin 4)) :=
  G0.image (fun σ : Equiv.Perm (Fin 4) => pair01.image σ)

def tripleOrbit0 : Finset (Finset (Fin 4)) :=
  G0.image (fun σ : Equiv.Perm (Fin 4) => triple023.image σ)

def orbit0 : Finset (Finset (Fin 4)) := pairOrbit0 ∪ tripleOrbit0

lemma orbit0_card : orbit0.card = 6 := by decide

lemma orbit0_spec {B : Finset (Fin 4)} (hB : B ∈ orbit0) :
    ∃ A ∈ ({pair01, triple023} : Finset (Finset (Fin 4))),
      ∃ σ ∈ G0, B = A.image σ := by
  rcases Finset.mem_union.mp hB with h | h
  · obtain ⟨σ, hσ, hσB⟩ := Finset.mem_image.mp h
    exact ⟨pair01, Finset.mem_insert_self _ _, σ, hσ, hσB.symm⟩
  · obtain ⟨σ, hσ, hσB⟩ := Finset.mem_image.mp h
    exact ⟨triple023, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), σ, hσ, hσB.symm⟩

lemma bform_triple023 : bform triple023 = lc := by
  unfold bform lc triple023
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]
  simp
  ring

def triple123 : Finset (Fin 4) := {1, 2, 3}

lemma bform_triple123 : bform triple123 = le := by
  unfold bform le triple123
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]
  simp
  ring

lemma image_triple123_of_fix0 {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    triple123.image σ = triple123 := by
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq ?_)
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hmem : ∀ i : Fin 4, i ∈ triple123 ↔ i ≠ 0 := by decide
    have hj0 : j ≠ 0 := (hmem j).mp hj
    have hσj0 : σ j ≠ 0 := by
      intro h
      exact hj0 (σ.injective (h.trans hσ.symm))
    exact (hmem (σ j)).mpr hσj0
  · rw [Finset.card_image_of_injective _ σ.injective]


lemma rename_sperm_le_of_fix0 {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ) le = le := by
  rw [← bform_triple123, rename_sperm_bform, image_triple123_of_fix0 hσ]

lemma rename_sperm_la_le_of_fix0 {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ) (la * le) = la * le := by
  rw [map_mul, rename_sperm_la, rename_sperm_le_of_fix0 hσ]

lemma lc_totalDegree : lc.totalDegree = 1 := by
  rw [← bform_triple023]
  exact bform_totalDegree triple023

lemma lb_totalDegree : lb.totalDegree = 1 := by
  rw [← bform_pair01]
  exact bform_totalDegree pair01

lemma pderiv_d0_wc1_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H) :
    MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 1 H) = 0 := by
  let H1 := MvPolynomial.weightedHomogeneousComponent wd 1 H
  let L0 := MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) H1
  let A := la * le
  let B := lb * lc
  let F' := B * L0
  have hQeq : Q0 * L0 = A * F' := by
    dsimp [A, B, F', L0]
    unfold Q0
    ring
  have hFsym : ∀ σ ∈ G0, MvPolynomial.rename (sperm σ) F' = F' := by
    intro σ hσ
    have hσ0 := (Finset.mem_filter.mp hσ).2
    apply rename_sperm_cancel (rename_sperm_la_le_of_fix0 hσ0) (mul_ne_zero la_ne le_ne)
    rw [← hQeq]
    exact rename_sperm_Q0_pderiv_d0_wc1_H_of_symmetric hPsymm hproj hσ0
  have hL0hom : L0.IsHomogeneous 1 := by
    have h := (isHomogeneous_weightedHomogeneousComponent (w := wd) (q := 1) hHhom).pderiv
      (i := some (Sum.inr (0 : Fin 2)))
    simpa [L0, H1] using h
  have hL0deg : L0.totalDegree ≤ 1 := totalDegree_le_of_isHomogeneous hL0hom
  have hBdeg : B.totalDegree ≤ 2 := by
    have h := MvPolynomial.totalDegree_mul_of_isDomain lb_ne lc_ne
    rw [lb_totalDegree, lc_totalDegree] at h
    exact le_of_eq h
  have hFdeg : F'.totalDegree < 6 := by
    by_cases hF : F' = 0
    · simp [hF]
    · have hBne : B ≠ 0 := mul_ne_zero lb_ne lc_ne
      have hL0ne : L0 ≠ 0 := by
        intro h
        exact hF (by simp [F', h])
      have h := MvPolynomial.totalDegree_mul_of_isDomain hBne hL0ne
      dsimp [F']
      omega
  have hbase : ∀ A ∈ ({pair01, triple023} : Finset (Finset (Fin 4))), bform A ∣ F' := by
    intro A hA
    rcases Finset.mem_insert.mp hA with h | h
    · rw [h, bform_pair01]
      exact ⟨lc * L0, by dsimp [F', B]; ring⟩
    · rw [Finset.mem_singleton.mp h, bform_triple023]
      exact ⟨lb * L0, by dsimp [F', B]; ring⟩
  have hF0 : F' = 0 :=
    eq_zero_of_rename_sperm_invariant_of_bform_dvd_orbit hFsym
      (by rw [orbit0_card]; exact hFdeg) hbase (fun B hB => orbit0_spec hB)
  dsimp [F'] at hF0
  exact (mul_eq_zero.mp hF0).resolve_left (mul_ne_zero lb_ne lc_ne)

def dperm01 : Vars 2 → Vars 2
  | none => none
  | some (Sum.inl i) => some (Sum.inl (sw01 i))
  | some (Sum.inr j) => some (Sum.inr (Equiv.swap (0 : Fin 2) 1 j))

lemma dperm01_bijective : Function.Bijective dperm01 := by
  constructor
  · intro x y h
    cases x with
    | none => cases y with
      | none => rfl
      | some y => cases y with
        | inl i => simp [dperm01] at h
        | inr j => simp [dperm01] at h
    | some x => cases x with
      | inl i => cases y with
        | none => simp [dperm01] at h
        | some y => cases y with
          | inl k => simp [dperm01] at h; exact congrArg (fun z => some (Sum.inl z)) h
          | inr j => simp [dperm01] at h
      | inr j => cases y with
        | none => simp [dperm01] at h
        | some y => cases y with
          | inl i => simp [dperm01] at h
          | inr k => simp [dperm01] at h; exact congrArg (fun z => some (Sum.inr z)) h
  · intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some y => cases y with
      | inl i => exact ⟨some (Sum.inl (sw01.symm i)), by simp [dperm01]⟩
      | inr j => exact ⟨some (Sum.inr ((Equiv.swap (0 : Fin 2) 1).symm j)), by simp [dperm01]⟩

lemma liftVar_dperm01 (v : Vars 2) :
    liftVar (dperm01 v) = permVars sw01 (liftVar v) := by
  cases v with
  | none => rfl
  | some v => cases v with
    | inl i => rfl
    | inr j =>
      fin_cases j
      · rfl
      · rfl

lemma lift_mapDomain_permVars_dperm01 (m : Vars 2 →₀ ℕ) :
    (lift m).mapDomain (permVars sw01) = lift (m.mapDomain dperm01) := by
  unfold lift
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro x hx
  exact (liftVar_dperm01 x).symm

lemma rename_dperm01_project_of_symmetric {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P) :
    MvPolynomial.rename dperm01 (project P) = project P := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective dperm01_bijective.2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ dperm01_bijective.1]
  rw [coeff_project, coeff_project]
  have h := coeff_perm_of_symmetric hP sw01 (lift m0)
  rw [lift_mapDomain_permVars_dperm01] at h
  exact h.symm

lemma rename_dperm01_d0 : MvPolynomial.rename dperm01 (d (0 : Fin 2)) = d (1 : Fin 2) := by
  simp [d, MvPolynomial.rename_X, dperm01]

lemma rename_dperm01_d1 : MvPolynomial.rename dperm01 (d (1 : Fin 2)) = d (0 : Fin 2) := by
  simp [d, MvPolynomial.rename_X, dperm01]

lemma rename_dperm01_la : MvPolynomial.rename dperm01 la = la := by
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [la, r, s, map_sub, MvPolynomial.rename_X, dperm01, sw01, h2, h3]
  ring

lemma rename_dperm01_lb : MvPolynomial.rename dperm01 lb = lb := by
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [lb, r, s, map_add, map_sub, MvPolynomial.rename_X, dperm01, sw01, h2, h3]
  ring

lemma rename_dperm01_lc : MvPolynomial.rename dperm01 lc = le := by
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [lc, le, r, s, map_add, map_sub, MvPolynomial.rename_X, dperm01, sw01, h2, h3]
  ring

lemma rename_dperm01_le : MvPolynomial.rename dperm01 le = lc := by
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [lc, le, r, s, map_add, map_sub, MvPolynomial.rename_X, dperm01, sw01, h2, h3]
  ring

lemma rename_dperm01_Q : MvPolynomial.rename dperm01 Q = Q := by
  rw [Q_eq]
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [rename_dperm01_d0, rename_dperm01_d1, rename_dperm01_la, rename_dperm01_lb,
    rename_dperm01_lc, rename_dperm01_le]
  ring

lemma rename_dperm01_H_of_symmetric {P : Poly 4} {H : Poly 2}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hproj : project P = Q * H) :
    MvPolynomial.rename dperm01 H = H := by
  have hinv := rename_dperm01_project_of_symmetric hP
  rw [hproj, map_mul, rename_dperm01_Q] at hinv
  exact mul_left_cancel₀ Q_ne hinv

lemma weight_wd_mapDomain_dperm01 (m : Vars 2 →₀ ℕ) :
    Finsupp.weight wd (m.mapDomain dperm01) = Finsupp.weight wd m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index_inj dperm01_bijective.1]
  apply Finsupp.sum_congr
  intro x hx
  cases x with
  | none => rfl
  | some x => cases x with
    | inl i => rfl
    | inr j =>
      fin_cases j
      · rfl
      · rfl

lemma rename_dperm01_wc1 (H : Poly 2) :
    MvPolynomial.rename dperm01 (MvPolynomial.weightedHomogeneousComponent wd 1 H) =
      MvPolynomial.weightedHomogeneousComponent wd 1 (MvPolynomial.rename dperm01 H) := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective dperm01_bijective.2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ dperm01_bijective.1]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [weight_wd_mapDomain_dperm01, MvPolynomial.coeff_rename_mapDomain _ dperm01_bijective.1]

lemma pderiv_d1_wc1_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H) :
    MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 1 H) = 0 := by
  let H1 := MvPolynomial.weightedHomogeneousComponent wd 1 H
  have hHinv := rename_dperm01_H_of_symmetric hPsymm hproj
  have hH1inv : MvPolynomial.rename dperm01 H1 = H1 := by
    dsimp [H1]
    rw [rename_dperm01_wc1, hHinv]
  have hL0 := pderiv_d0_wc1_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj
  have h := MvPolynomial.pderiv_rename dperm01_bijective.1 (some (Sum.inr (0 : Fin 2))) H1
  rw [hH1inv, hL0, map_zero] at h
  simpa [dperm01, d] using h

lemma wc1_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H) :
    MvPolynomial.weightedHomogeneousComponent wd 1 H = 0 := by
  have hw : (MvPolynomial.weightedHomogeneousComponent wd 1 H).IsWeightedHomogeneous wd 1 :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 1 H
  have heuler := hw.sum_weight_X_mul_pderiv
  have hd0 := pderiv_d0_wc1_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj
  have hd1 := pderiv_d1_wc1_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj
  have hsum : ∑ i : Vars 2, wd i •
      (MvPolynomial.X i * MvPolynomial.pderiv i
        (MvPolynomial.weightedHomogeneousComponent wd 1 H)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    cases i with
    | none => simp [wd]
    | some i => cases i with
      | inl j => simp [wd]
      | inr j =>
        fin_cases j
        · simp [wd, hd0]
        · simp [wd, hd1]
  rw [hsum] at heuler
  simpa using heuler.symm


lemma Q0_ne : Q0 ≠ 0 := by
  unfold Q0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero la_ne lb_ne) lc_ne) le_ne

lemma Q0_totalDegree : Q0.totalDegree = 4 := by
  unfold Q0
  rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero (mul_ne_zero la_ne lb_ne) lc_ne) le_ne,
    MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero la_ne lb_ne) lc_ne,
    MvPolynomial.totalDegree_mul_of_isDomain la_ne lb_ne,
    la_totalDegree, lb_totalDegree, lc_totalDegree]
  have hle : le.totalDegree = 1 := by
    rw [← bform_triple123]
    exact bform_totalDegree triple123
  rw [hle]

lemma wc_sub_one_pderiv_d0_commute {q : ℕ} (hq : 1 ≤ q) (F : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd (q - 1)
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) F) =
      MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd q F) := by
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_weightedHomogeneousComponent]
  have hwt : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) =
      Finsupp.weight wd m + 1 := by
    rw [map_add, Finsupp.weight_single]
    simp [wd]
  by_cases hw : Finsupp.weight wd m = q - 1
  · have hwq : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) = q := by
      rw [hwt, hw]
      omega
    rw [if_pos hw, if_pos hwq]
  · have hwq : Finsupp.weight wd (m + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) ≠ q := by
      rw [hwt]
      omega
    rw [if_neg hw, if_neg hwq]
    simp

lemma wc0_pderiv_d0_sq_commute (F : Poly 2) :
    MvPolynomial.weightedHomogeneousComponent wd 0
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) F)) =
      MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.weightedHomogeneousComponent wd 2 F)) := by
  have h1 := wc_sub_one_pderiv_d0_commute (q := 2) (by norm_num) F
  have h2 := wc_sub_one_pderiv_d0_commute (q := 1) (by norm_num)
    (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) F)
  rw [h2, h1]

lemma coeff_project_rename_sperm_d0_add {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) {m u : Vars 2 →₀ ℕ}
    (hm : ∀ j : Fin 2, m (some (Sum.inr j)) = 0)
    (hu : u (some (Sum.inr (1 : Fin 2))) = 0) :
    MvPolynomial.coeff ((m + u).mapDomain (sperm σ)) (project P) =
      MvPolynomial.coeff (m + u) (project P) := by
  apply coeff_project_perm hP σ
  apply lift_mapDomain_permVars_sperm
  intro x hx
  apply permVars_liftVar_sperm_of σ hσ x
  have hsub := Finsupp.support_add hx
  rcases Finset.mem_union.mp hsub with h | h
  · exact Or.inr (fun j hxj => (Finsupp.mem_support_iff.mp h) (hxj.symm ▸ hm j))
  · cases x with
    | none => exact Or.inr (fun j hxj => by simp at hxj)
    | some x => cases x with
      | inl i => exact Or.inr (fun j hxj => by simp at hxj)
      | inr j =>
        fin_cases j
        · exact Or.inl rfl
        · exact absurd (Finsupp.mem_support_iff.mp h) (by simpa [hu])

lemma rename_sperm_wc0_pderiv_d0_sq_project {P : Poly 4}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ)
        (MvPolynomial.weightedHomogeneousComponent wd 0
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
            (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) (project P)))) =
      MvPolynomial.weightedHomogeneousComponent wd 0
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) (project P))) := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective (sperm_bijective σ).2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ (sperm_bijective σ).1]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [weight_wd_mapDomain_sperm]
  by_cases hw : Finsupp.weight wd m0 = 0
  · rw [if_pos hw, if_pos hw]
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv]
    have hd0 : m0 (some (Sum.inr (0 : Fin 2))) = 0 := dfree_of_weight_wd_eq_zero hw 0
    have hd0' : (m0.mapDomain (sperm σ)) (some (Sum.inr (0 : Fin 2))) = 0 := by
      have h := Finsupp.mapDomain_apply (sperm_bijective σ).1 m0 (some (Sum.inr (0 : Fin 2)))
      simpa [sperm] using h.trans hd0
    have hmon : (m0 + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) +
        Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 =
        m0 + Finsupp.single (some (Sum.inr (0 : Fin 2))) 2 := by
      rw [add_assoc, ← Finsupp.single_add]
    have hmon' : ((m0.mapDomain (sperm σ)) + Finsupp.single (some (Sum.inr (0 : Fin 2))) 1) +
        Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 =
        (m0.mapDomain (sperm σ)) + Finsupp.single (some (Sum.inr (0 : Fin 2))) 2 := by
      rw [add_assoc, ← Finsupp.single_add]
    have hmap : (m0.mapDomain (sperm σ)) + Finsupp.single (some (Sum.inr (0 : Fin 2))) 2 =
        (m0 + Finsupp.single (some (Sum.inr (0 : Fin 2))) 2).mapDomain (sperm σ) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rfl
    have hu : (Finsupp.single (some (Sum.inr (0 : Fin 2))) 2 : Vars 2 →₀ ℕ)
        (some (Sum.inr (1 : Fin 2))) = 0 := by
      simp
    have hcoeff := coeff_project_rename_sperm_d0_add hP hσ (dfree_of_weight_wd_eq_zero hw) hu
    rw [hmon, hmon', hmap]
    have h1 : (m0 + (Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 : Vars 2 →₀ ℕ)) (some (Sum.inr (0 : Fin 2))) = 1 := by
      simp [hd0]
    have h1' : ((m0.mapDomain (sperm σ)) + (Finsupp.single (some (Sum.inr (0 : Fin 2))) 1 : Vars 2 →₀ ℕ))
        (some (Sum.inr (0 : Fin 2))) = 1 := by
      simp [hd0']
    rw [hd0, hd0', h1, h1']
    simpa using hcoeff.symm
  · rw [if_neg hw, if_neg hw]

lemma wc0_pderiv_d0_sq_project_eq_Q0_mul {P : Poly 4} {H : Poly 2}
    (hproj : project P = Q * H) (hH0 : MvPolynomial.weightedHomogeneousComponent wd 0 H = 0) :
    MvPolynomial.weightedHomogeneousComponent wd 0
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) (project P))) =
      Q0 * MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.weightedHomogeneousComponent wd 2 H)) := by
  rw [hproj, wc0_pderiv_d0_sq_commute, wc2_Q_mul, hH0, mul_zero, add_zero]
  simp [MvPolynomial.pderiv_mul, pderiv_d0_Q0]

lemma rename_sperm_Q0_pderiv_d0_sq_wc2_H_of_symmetric {P : Poly 4} {H : Poly 2}
    (hP : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hproj : project P = Q * H) (hH0 : MvPolynomial.weightedHomogeneousComponent wd 0 H = 0)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ 0 = 0) :
    MvPolynomial.rename (sperm σ)
        (Q0 * MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
            (MvPolynomial.weightedHomogeneousComponent wd 2 H))) =
      Q0 * MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
          (MvPolynomial.weightedHomogeneousComponent wd 2 H)) := by
  have hinv := rename_sperm_wc0_pderiv_d0_sq_project hP hσ
  rwa [wc0_pderiv_d0_sq_project_eq_Q0_mul hproj hH0] at hinv

lemma pderiv_d0_sq_wc2_H_homogeneous_zero {H : Poly 2} (hHhom : H.IsHomogeneous 2) :
    (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
      (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 2 H))).IsHomogeneous 0 := by
  have h1 := (isHomogeneous_weightedHomogeneousComponent (w := wd) (q := 2) hHhom).pderiv
    (i := some (Sum.inr (0 : Fin 2)))
  have h2 := h1.pderiv (i := some (Sum.inr (0 : Fin 2)))
  simpa using h2

lemma pderiv_d0_sq_wc2_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H)
    (hH0 : MvPolynomial.weightedHomogeneousComponent wd 0 H = 0) :
    MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
      (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 2 H)) = 0 := by
  set C0 := MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
    (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2)))
      (MvPolynomial.weightedHomogeneousComponent wd 2 H)) with hC0def
  have hC0hom : C0.IsHomogeneous 0 := pderiv_d0_sq_wc2_H_homogeneous_zero hHhom
  have hC0deg : C0.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (totalDegree_le_of_isHomogeneous hC0hom)
  have hC0eq : C0 = MvPolynomial.C (C0.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hC0deg
  by_contra hne
  have hcc : C0.coeff 0 ≠ 0 := by
    intro h
    apply hne
    rw [hC0eq, h, MvPolynomial.C_0]
  have hQinv : ∀ σ ∈ G0, MvPolynomial.rename (sperm σ) Q0 = Q0 := by
    intro σ hσ
    have hσ0 := (Finset.mem_filter.mp hσ).2
    have hinv := rename_sperm_Q0_pderiv_d0_sq_wc2_H_of_symmetric hPsymm hproj hH0 hσ0
    rw [← hC0def, hC0eq, map_mul, MvPolynomial.rename_C] at hinv
    exact mul_right_cancel₀ (MvPolynomial.C_ne_zero.mpr hcc) hinv
  have hbase : ∀ A ∈ ({pair01, triple023} : Finset (Finset (Fin 4))), bform A ∣ Q0 := by
    intro A hA
    rcases Finset.mem_insert.mp hA with h | h
    · rw [h, bform_pair01]
      exact ⟨la * lc * le, by unfold Q0; ring⟩
    · rw [Finset.mem_singleton.mp h, bform_triple023]
      exact ⟨la * lb * le, by unfold Q0; ring⟩
  have hQ0 : Q0 = 0 :=
    eq_zero_of_rename_sperm_invariant_of_bform_dvd_orbit hQinv
      (by rw [orbit0_card, Q0_totalDegree]; norm_num) hbase (fun B hB => orbit0_spec hB)
  exact Q0_ne hQ0

lemma rename_dperm01_wc (H : Poly 2) (q : ℕ) :
    MvPolynomial.rename dperm01 (MvPolynomial.weightedHomogeneousComponent wd q H) =
      MvPolynomial.weightedHomogeneousComponent wd q (MvPolynomial.rename dperm01 H) := by
  ext m
  obtain ⟨m0, rfl⟩ := Finsupp.mapDomain_surjective dperm01_bijective.2 m
  rw [MvPolynomial.coeff_rename_mapDomain _ dperm01_bijective.1]
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [weight_wd_mapDomain_dperm01, MvPolynomial.coeff_rename_mapDomain _ dperm01_bijective.1]

lemma pderiv_d1_sq_wc2_H_eq_zero_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H)
    (hH0 : MvPolynomial.weightedHomogeneousComponent wd 0 H = 0) :
    MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2)))
      (MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2)))
        (MvPolynomial.weightedHomogeneousComponent wd 2 H)) = 0 := by
  let H2 := MvPolynomial.weightedHomogeneousComponent wd 2 H
  have hHinv := rename_dperm01_H_of_symmetric hPsymm hproj
  have hH2inv : MvPolynomial.rename dperm01 H2 = H2 := by
    dsimp [H2]
    rw [rename_dperm01_wc, hHinv]
  have hC0 := pderiv_d0_sq_wc2_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj hH0
  have h := MvPolynomial.pderiv_rename dperm01_bijective.1 (some (Sum.inr (0 : Fin 2))) H2
  rw [hH2inv] at h
  have h2 := MvPolynomial.pderiv_rename dperm01_bijective.1 (some (Sum.inr (0 : Fin 2)))
    (MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) H2)
  rw [← h, hC0, map_zero] at h2
  simpa [dperm01, d] using h2

lemma support_wd_eq_one_of_weight_eq {m : Vars 2 →₀ ℕ}
    (h : Finsupp.weight wd m = Finsupp.weight (fun _ => 1) m) :
    ∀ v ∈ m.support, wd v = 1 := by
  intro v hv
  by_contra hne
  have hle : wd v ≤ 1 := wd_le_one v
  have hltwd : wd v < 1 := lt_of_le_of_ne hle hne
  have hmv : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hlt : m v • wd v < m v • (fun _ => 1) v := by
    simpa using Nat.mul_lt_mul_of_pos_left hltwd hmv
  have hsum := Finset.sum_lt_sum (s := m.support)
    (f := fun i => m i • wd i) (g := fun i => m i • (fun _ => 1) i)
    (fun i hi => Nat.mul_le_mul_left _ (wd_le_one i)) ⟨v, hv, hlt⟩
  rw [Finsupp.weight_apply, Finsupp.weight_apply] at h
  dsimp [Finsupp.sum] at h hsum
  exact (ne_of_lt hsum) h

lemma exists_d_of_wd_eq_one {v : Vars 2} (h : wd v = 1) :
    ∃ j : Fin 2, v = some (Sum.inr j) := by
  cases v with
  | none => simp [wd] at h
  | some v => cases v with
    | inl i => simp [wd] at h
    | inr j => exact ⟨j, rfl⟩

lemma weight_wd_le_weight_one (m : Vars 2 →₀ ℕ) :
    Finsupp.weight wd m ≤ Finsupp.weight (fun _ => 1) m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  apply Finset.sum_le_sum
  intro v hv
  exact Nat.mul_le_mul_left _ (wd_le_one v)

lemma pderiv_eq_zero_of_wd_eq_zero_of_homogeneous_weighted {H2 : Poly 2}
    (hH2hom : H2.IsHomogeneous 2) (hH2w : H2.IsWeightedHomogeneous wd 2)
    {i : Vars 2} (hi : wd i = 0) :
    MvPolynomial.pderiv i H2 = 0 := by
  by_contra hne
  have hw : (MvPolynomial.pderiv i H2).IsWeightedHomogeneous wd 2 :=
    hH2w.pderiv (by simp [hi])
  have hh : (MvPolynomial.pderiv i H2).IsHomogeneous 1 := hH2hom.pderiv
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
  have hcoeff := MvPolynomial.mem_support_iff.mp hm
  have hwm := hw hcoeff
  have hhm : Finsupp.weight (fun _ => 1) m = 1 := hh hcoeff
  have hle := weight_wd_le_weight_one m
  omega

lemma nsmul_eq_d_mul_pderiv_of_weighted {H2 : Poly 2} {n : ℕ}
    (hH2w : H2.IsWeightedHomogeneous wd n) :
    n • H2 =
      MvPolynomial.X (some (Sum.inr (0 : Fin 2))) *
          MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) H2 +
        MvPolynomial.X (some (Sum.inr (1 : Fin 2))) *
          MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2))) H2 := by
  have heuler := hH2w.sum_weight_X_mul_pderiv
  have hsub : ∑ x ∈ ({some (Sum.inr (0 : Fin 2)),
      some (Sum.inr (1 : Fin 2))} : Finset (Vars 2)),
      wd x • (MvPolynomial.X x * MvPolynomial.pderiv x H2) =
      ∑ i : Vars 2, wd i • (MvPolynomial.X i * MvPolynomial.pderiv i H2) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x hx hxnot
    cases x with
    | none => simp [wd]
    | some x => cases x with
      | inl i => simp [wd]
      | inr j =>
        fin_cases j
        · exact absurd (Finset.mem_insert_self _ _) hxnot
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxnot
  have hsum : ∑ i : Vars 2, wd i • (MvPolynomial.X i * MvPolynomial.pderiv i H2) =
      MvPolynomial.X (some (Sum.inr (0 : Fin 2))) *
          MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) H2 +
        MvPolynomial.X (some (Sum.inr (1 : Fin 2))) *
          MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2))) H2 :=
    hsub.symm.trans (by simp [Finset.sum_insert, wd])
  rw [hsum] at heuler
  exact heuler.symm


lemma pderiv_pderiv_commute {σ : Type*} [DecidableEq σ] (i j : σ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  have hmon : (m + Finsupp.single i 1) + Finsupp.single j 1 =
      (m + Finsupp.single j 1) + Finsupp.single i 1 := by
    ac_rfl
  rw [hmon]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := fun h => hij h.symm
    have h1 : (m + (Finsupp.single i 1 : σ →₀ ℕ)) j = m j := by simp [Finsupp.single_apply, hji]
    have h2 : (m + (Finsupp.single j 1 : σ →₀ ℕ)) i = m i := by simp [Finsupp.single_apply, hij]
    rw [h1, h2]
    ring

lemma wc2_H_eq_C_mul_d_mul_d_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H)
    (hH0 : MvPolynomial.weightedHomogeneousComponent wd 0 H = 0) :
    ∃ c : ℚ, MvPolynomial.weightedHomogeneousComponent wd 2 H =
      MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2)) := by
  set H2 := MvPolynomial.weightedHomogeneousComponent wd 2 H with hH2def
  have hh : H2.IsHomogeneous 2 := isHomogeneous_weightedHomogeneousComponent hHhom
  have hw : H2.IsWeightedHomogeneous wd 2 :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 2 H
  have hC0 := pderiv_d0_sq_wc2_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj hH0
  have hC1 := pderiv_d1_sq_wc2_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj hH0
  set A0 := MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) H2 with hA0def
  set A1 := MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2))) H2 with hA1def
  have hA0w : A0.IsWeightedHomogeneous wd 1 := by
    rw [hA0def]
    exact hw.pderiv (by simp [wd])
  have hA1w : A1.IsWeightedHomogeneous wd 1 := by
    rw [hA1def]
    exact hw.pderiv (by simp [wd])
  have hA0eq : A0 = MvPolynomial.X (some (Sum.inr (1 : Fin 2))) *
      MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2))) A0 := by
    have heuler := nsmul_eq_d_mul_pderiv_of_weighted hA0w
    rw [hC0, mul_zero, zero_add] at heuler
    simpa using heuler
  have hA1eq : A1 = MvPolynomial.X (some (Sum.inr (0 : Fin 2))) *
      MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) A1 := by
    have heuler := nsmul_eq_d_mul_pderiv_of_weighted hA1w
    rw [hC1, mul_zero, add_zero] at heuler
    simpa using heuler
  set c := MvPolynomial.pderiv (some (Sum.inr (1 : Fin 2))) A0 with hcdef
  have hcc : MvPolynomial.pderiv (some (Sum.inr (0 : Fin 2))) A1 = c := by
    rw [hA1def, hcdef, hA0def]
    exact pderiv_pderiv_commute _ _ _
  have hA0hom : A0.IsHomogeneous 1 := by
    rw [hA0def]
    exact hh.pderiv
  have hc_hom : c.IsHomogeneous 0 := by
    rw [hcdef]
    exact hA0hom.pderiv
  have hc_deg : c.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (totalDegree_le_of_isHomogeneous hc_hom)
  set cc := c.coeff 0 with hccdef
  have hc_eq : c = MvPolynomial.C cc :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hc_deg
  have hA0eq' : A0 = MvPolynomial.X (some (Sum.inr (1 : Fin 2))) *
      MvPolynomial.C cc := by
    rw [hA0eq, hc_eq]
  have hA1eq' : A1 = MvPolynomial.X (some (Sum.inr (0 : Fin 2))) *
      MvPolynomial.C cc := by
    rw [hA1eq, hcc, hc_eq]
  have heuler := nsmul_eq_d_mul_pderiv_of_weighted hw
  rw [← hA0def, ← hA1def, hA0eq', hA1eq'] at heuler
  have h2 : (2 : ℕ) • H2 = (2 : ℕ) •
      ((MvPolynomial.X (some (Sum.inr (0 : Fin 2))) *
        MvPolynomial.X (some (Sum.inr (1 : Fin 2))) * MvPolynomial.C cc) : Poly 2) := by
    rw [heuler, nsmul_eq_mul]
    ring
  have hH2eq := nsmul_right_injective (M := Poly 2) (by norm_num : (2 : ℕ) ≠ 0) h2
  refine ⟨cc, ?_⟩
  rw [hH2eq]
  have hd0 : MvPolynomial.X (some (Sum.inr (0 : Fin 2))) = d (0 : Fin 2) := rfl
  have hd1 : MvPolynomial.X (some (Sum.inr (1 : Fin 2))) = d (1 : Fin 2) := rfl
  rw [hd0, hd1]
  ring

lemma H_eq_C_mul_d_mul_d_of_symmetric_homogeneous_six {P : Poly 4} {H : Poly 2}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hPhom : P.IsHomogeneous 6) (hHhom : H.IsHomogeneous 2) (hproj : project P = Q * H) :
    ∃ c : ℚ, H = MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2)) := by
  have h0 := wc0_H_eq_zero_of_symmetric_homogeneous_six hPsymm hPhom hproj
  have h1 := wc1_H_eq_zero_of_symmetric_homogeneous_six hPsymm hHhom hproj
  obtain ⟨c, hc⟩ := wc2_H_eq_C_mul_d_mul_d_of_symmetric_homogeneous_six hPsymm hHhom hproj h0
  have hdecomp := H_decomp hHhom
  rw [h0, h1, hc] at hdecomp
  exact ⟨c, by simpa using hdecomp⟩

lemma project_eq_C_mul_d_mul_d_mul_Q_of_symmetric_homogeneous_six {P : Poly 4}
    (hPsymm : ∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P)
    (hPhom : P.IsHomogeneous 6) (hdvd : Q ∣ project P) :
    ∃ c : ℚ, project P =
      MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q) := by
  obtain ⟨H, hH⟩ := hdvd
  have hFhom := isHomogeneous_project hPhom
  have hHhom := isHomogeneous_of_mul_of_isHomogeneous Q_hom Q_ne hFhom
    (by norm_num : 4 ≤ 6) hH.symm
  obtain ⟨c, hc⟩ := H_eq_C_mul_d_mul_d_of_symmetric_homogeneous_six hPsymm hPhom hHhom hH
  refine ⟨c, ?_⟩
  rw [hH, hc]
  ring

lemma weightedHomogeneousComponent_eq_zero_of_isHomogeneous_lt
    {σ : Type*} [DecidableEq σ] {w : σ → ℕ} (hw : ∀ v, w v ≤ (1 : σ → ℕ) v)
    {F : MvPolynomial σ ℚ} {k q : ℕ} (hF : F.IsHomogeneous k) (hk : k < q) :
    MvPolynomial.weightedHomogeneousComponent w q F = 0 := by
  ext d
  by_cases hd : MvPolynomial.coeff d F = 0
  · simp [MvPolynomial.coeff_weightedHomogeneousComponent, hd]
  · have hdeg := hF hd
    have hle : Finsupp.weight w d ≤ Finsupp.weight (1 : σ → ℕ) d := by
      unfold Finsupp.weight
      apply Finsupp.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ (hw i)
    have hne : Finsupp.weight w d ≠ q := by omega
    simp [MvPolynomial.coeff_weightedHomogeneousComponent, hne]

lemma rename_permVars_r (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial.rename (permVars σ) (r 4) = r 4 := by
  simp [r, permVars]

lemma r_homogeneous : (r 4).IsHomogeneous 1 := by
  unfold r
  exact MvPolynomial.isHomogeneous_X _ _

lemma project_r : project (r 4) = r 2 := by
  rw [project_eq]
  simp [gproj, r]

lemma project_r_pow (m : ℕ) : project ((r 4) ^ m) = (r 2) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, project_eq, MvPolynomial.eval₂_one]
  | succ m ih => rw [pow_succ, project_mul, ih, project_r, pow_succ]

lemma r_weight : (r 2).IsWeightedHomogeneous wd 0 := by
  unfold r
  simpa [wd] using MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wd none

lemma wc4_Q : MvPolynomial.weightedHomogeneousComponent wd 4 Q = Q4 := by
  have h0 := Q0_weight.weightedHomogeneousComponent_ne 4 (by norm_num)
  have h2 := Q2_weight.weightedHomogeneousComponent_ne 4 (by norm_num)
  have h4 := Q4_weight.weightedHomogeneousComponent_same
  rw [Q_sum, map_add, map_add, h0, h2, h4]
  simp

lemma Q4_ne : Q4 ≠ 0 := by
  intro h
  have hpoint : (MvPolynomial.eval point1) (d (0 : Fin 2) ^ 2 + d (1 : Fin 2) ^ 2) = 1 := by
    simp [d, point1]
  have hz : (MvPolynomial.eval point1) Q4 = 0 := by simp [h]
  rw [Q4, map_pow, hpoint] at hz
  norm_num at hz

lemma six_le_totalDegree_of_admissible_true {F : Poly 4} (hF : Admissible true F) :
    6 ≤ F.totalDegree := by
  by_contra hlt
  have hlt' : F.totalDegree < 6 := Nat.lt_of_not_ge hlt
  set k := F.totalDegree with hkdef
  set m := 6 - k with hmdef
  have hk6 : k + m = 6 := Nat.add_sub_of_le (le_of_lt hlt')
  set G := F * (r 4) ^ m with hGdef
  have hGsymm : ∀ σ : Equiv.Perm (Fin 4),
      MvPolynomial.rename (permVars σ) G = G := by
    intro σ
    rw [hGdef, map_mul, map_pow, hF.2.1 σ, rename_permVars_r]
  have hGhom : G.IsHomogeneous 6 := by
    have h := hF.2.2.1.mul (r_homogeneous.pow m)
    have hdeg : k + 1 * m = 6 := by simpa [hk6] using hk6
    rw [hGdef]
    exact hdeg ▸ h
  have hGproj : project G = project F * (r 2) ^ m := by
    rw [hGdef, project_mul, project_r_pow]
  have hdvd : Q ∣ project G := by
    obtain ⟨H, hH⟩ := hF.2.2.2.1
    refine ⟨H * (r 2) ^ m, ?_⟩
    rw [hGproj, hH]
    ring
  have hr2ne : (r 2) ^ m ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hGnzproj : project G ≠ 0 := by
    rw [hGproj]
    exact mul_ne_zero (hF.2.2.2.2 rfl) hr2ne
  obtain ⟨c, hc⟩ := project_eq_C_mul_d_mul_d_mul_Q_of_symmetric_homogeneous_six
    hGsymm hGhom hdvd
  have hcne : c ≠ 0 := by
    intro h0
    apply hGnzproj
    rw [hc, h0, MvPolynomial.C_0, zero_mul]
  have hrpow : ((r 2) ^ m).IsWeightedHomogeneous wd 0 := by
    simpa using r_weight.pow m
  have hFcomp : MvPolynomial.weightedHomogeneousComponent wd 6 (project F) = 0 :=
    weightedHomogeneousComponent_eq_zero_of_isHomogeneous_lt
      (fun v => by simpa using wd_le_one v) (isHomogeneous_project hF.2.2.1) hlt'
  have hL : MvPolynomial.weightedHomogeneousComponent wd 6 (project G) = 0 := by
    rw [hGproj, mul_comm (project F) ((r 2) ^ m)]
    have h := wc_mul_of_isWeightedHomogeneous (H := project F) hrpow 6
    change MvPolynomial.weightedHomogeneousComponent wd 6 ((r 2) ^ m * project F) =
      (r 2) ^ m * MvPolynomial.weightedHomogeneousComponent wd 6 (project F) at h
    rw [hFcomp, mul_zero] at h
    exact h
  have hd01 : (d (0 : Fin 2) * d (1 : Fin 2)).IsWeightedHomogeneous wd 2 := by
    simpa using d0_weight.mul d1_weight
  have hcomp : MvPolynomial.weightedHomogeneousComponent wd 6
      (d (0 : Fin 2) * d (1 : Fin 2) * Q) =
      d (0 : Fin 2) * d (1 : Fin 2) * Q4 := by
    have h := wc_mul_of_isWeightedHomogeneous (H := Q) hd01 4
    change MvPolynomial.weightedHomogeneousComponent wd 6
        (d (0 : Fin 2) * d (1 : Fin 2) * Q) =
      d (0 : Fin 2) * d (1 : Fin 2) *
        MvPolynomial.weightedHomogeneousComponent wd 4 Q at h
    rw [wc4_Q] at h
    exact h
  have hR : MvPolynomial.weightedHomogeneousComponent wd 6
      (MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q)) =
      MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q4) := by
    rw [MvPolynomial.weightedHomogeneousComponent_C_mul, hcomp]
  have hzero : MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q4) = 0 := by
    have h := congrArg (MvPolynomial.weightedHomogeneousComponent wd 6) hc
    rw [hR, hL] at h
    exact h.symm
  have hd0ne : d (0 : Fin 2) ≠ 0 := MvPolynomial.X_ne_zero _
  have hd1ne : d (1 : Fin 2) ≠ 0 := MvPolynomial.X_ne_zero _
  have hprodne : MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q4) ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hcne)
      (mul_ne_zero (mul_ne_zero hd0ne hd1ne) Q4_ne)
  exact hprodne hzero

lemma project_sum {ι : Type*} (s : Finset ι) (f : ι → Poly 4) :
    project (∑ i ∈ s, f i) = ∑ i ∈ s, project (f i) := by
  unfold project
  exact MvPolynomial.eval₂_sum _ _ _ _

lemma project_monomial_of_three_d {m : Vars 4 →₀ ℕ}
    (h : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card)
    (c : ℚ) : project (MvPolynomial.monomial m c) = 0 := by
  have hex : ∃ i : Fin 4, i ≠ 0 ∧ i ≠ 1 ∧ m (some (Sum.inr i)) ≠ 0 := by
    by_contra hnot
    have hforall : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → m (some (Sum.inr i)) = 0 := by
      intro i hi0 hi1
      by_contra hmi
      exact hnot ⟨i, hi0, hi1, hmi⟩
    have hsub : (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)) ⊆
        ({0, 1} : Finset (Fin 4)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnotmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnotmem
      push_neg at hnotmem
      exact hi (hforall i hnotmem.1 hnotmem.2)
    have hcard : (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card ≤
        ({0, 1} : Finset (Fin 4)).card := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    omega
  obtain ⟨i, hi0, hi1, hmi⟩ := hex
  have hmem : (some (Sum.inr i) : Vars 4) ∈ m.support := Finsupp.mem_support_iff.mpr hmi
  have hg : gproj (some (Sum.inr i) : Vars 4) = 0 := by
    simp [gproj, hi0, hi1]
  rw [project_eq, MvPolynomial.eval₂_monomial]
  apply mul_eq_zero_of_right _
  apply Finsupp.prod_eq_zero_iff.mpr
  refine ⟨some (Sum.inr i), hmem, ?_⟩
  rw [hg, zero_pow hmi]

lemma project_rename_monomial_of_three_d {m : Vars 4 →₀ ℕ}
    (h : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card)
    (c : ℚ) (σ : Equiv.Perm (Fin 4)) :
    project (MvPolynomial.rename (permVars σ) (MvPolynomial.monomial m c)) = 0 := by
  rw [MvPolynomial.rename_monomial]
  apply project_monomial_of_three_d _ c
  let S := Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)
  have hSinj : Function.Injective (fun i : Fin 4 => σ i) := σ.injective
  have hcard : (S.image (fun i : Fin 4 => σ i)).card = S.card :=
    Finset.card_image_of_injective _ hSinj
  have hsub : S.image (fun i : Fin 4 => σ i) ⊆
      Finset.univ.filter (fun j : Fin 4 =>
        (m.mapDomain (permVars σ)) (some (Sum.inr j)) ≠ 0) := by
    intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨i, hiS, rfl⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmi : m (some (Sum.inr i)) ≠ 0 := by
      simpa [S] using hiS
    have hpv : permVars σ (some (Sum.inr i) : Vars 4) = some (Sum.inr (σ i)) := rfl
    have happ := Finsupp.mapDomain_apply (permVars_bijective σ).injective m (some (Sum.inr i))
    -- happ : mapDomain (permVars σ) m (permVars σ (some (Sum.inr i))) = m (some (Sum.inr i))
    rw [← hpv, happ]
    exact hmi
  have hle := Finset.card_le_card hsub
  have hS : 3 ≤ S.card := h
  omega

lemma project_permSum_monomial_of_three_d {m : Vars 4 →₀ ℕ}
    (h : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => m (some (Sum.inr i)) ≠ 0)).card)
    (c : ℚ) : project (permSum (MvPolynomial.monomial m c)) = 0 := by
  unfold permSum
  rw [project_sum]
  apply Finset.sum_eq_zero
  intro σ _
  exact project_rename_monomial_of_three_d h c σ

lemma project_sexticRemainder (a : SexticMonomial →₀ ℚ) :
    project (sexticRemainder a) = 0 := by
  unfold sexticRemainder Finsupp.sum
  rw [project_sum]
  apply Finset.sum_eq_zero
  intro e he
  exact project_permSum_monomial_of_three_d e.2.2 (a e)

lemma permSum_homogeneous {P : Poly 4} {k : ℕ} (h : P.IsHomogeneous k) :
    (permSum P).IsHomogeneous k := by
  unfold permSum
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  exact h.rename_isHomogeneous

lemma sexticRemainder_symmetric (a : SexticMonomial →₀ ℚ) (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial.rename (permVars σ) (sexticRemainder a) = sexticRemainder a := by
  unfold sexticRemainder Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact permSum_symmetric _ _

lemma sexticRemainder_homogeneous (a : SexticMonomial →₀ ℚ) :
    (sexticRemainder a).IsHomogeneous 6 := by
  unfold sexticRemainder Finsupp.sum
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply permSum_homogeneous
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_apply]
  exact e.2.1

lemma true_minimizer_iff {P : Poly 4} : IsMinimizer true P ↔
    ∃ (c : ℚ) (a : SexticMonomial →₀ ℚ),
      c ≠ 0 ∧ P = MvPolynomial.C c * sextic + sexticRemainder a := by
  constructor
  · intro hP
    have hmindeg : P.totalDegree ≤ sextic.totalDegree :=
      hP.2 sextic admissible_true_sextic
    have hlow := six_le_totalDegree_of_admissible_true hP.1
    have hs := sextic_totalDegree
    have hdeg : P.totalDegree = 6 := by omega
    have hPhom : P.IsHomogeneous 6 := by
      rw [← hdeg]
      exact hP.1.2.2.1
    obtain ⟨c, hc⟩ := project_eq_C_mul_d_mul_d_mul_Q_of_symmetric_homogeneous_six
      hP.1.2.1 hPhom hP.1.2.2.2.1
    have hcne : c ≠ 0 := by
      intro h0
      apply hP.1.2.2.2.2 rfl
      rw [hc, h0, MvPolynomial.C_0, zero_mul]
    set R := P - MvPolynomial.C c * sextic with hRdef
    have hRsymm : ∀ σ : Equiv.Perm (Fin 4),
        MvPolynomial.rename (permVars σ) R = R := by
      intro σ
      rw [hRdef, map_sub, map_mul, MvPolynomial.rename_C, hP.1.2.1 σ,
        sextic_symmetric σ]
    have hRhom : R.IsHomogeneous 6 :=
      hPhom.sub (sextic_homogeneous.C_mul c)
    have hRproj : project R = 0 := by
      rw [hRdef, project_sub, project_C_mul, project_sextic, hc, sub_self]
    obtain ⟨a, ha⟩ := exists_sexticRemainder_of_symmetric_homogeneous_degree_six_of_project_eq_zero
      hRsymm hRhom hRproj
    refine ⟨c, a, hcne, ?_⟩
    have hPeq : MvPolynomial.C c * sextic + R = P := by
      rw [hRdef]
      ring
    rw [← ha] at hPeq
    exact hPeq.symm
  · rintro ⟨c, a, hcne, rfl⟩
    have hRproj := project_sexticRemainder a
    have hproj : project (MvPolynomial.C c * sextic + sexticRemainder a) =
        MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2) * Q) := by
      rw [project_add, project_C_mul, project_sextic, hRproj, add_zero]
    have hd0ne : d (0 : Fin 2) ≠ 0 := MvPolynomial.X_ne_zero _
    have hd1ne : d (1 : Fin 2) ≠ 0 := MvPolynomial.X_ne_zero _
    have hbase : d (0 : Fin 2) * d (1 : Fin 2) * Q ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd0ne hd1ne) Q_ne
    have hprojne : project (MvPolynomial.C c * sextic + sexticRemainder a) ≠ 0 := by
      rw [hproj]
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hcne) hbase
    have hPne : MvPolynomial.C c * sextic + sexticRemainder a ≠ 0 := by
      intro hz
      apply hprojne
      rw [hz, project_zero]
    have hPsymm : ∀ σ : Equiv.Perm (Fin 4),
        MvPolynomial.rename (permVars σ)
          (MvPolynomial.C c * sextic + sexticRemainder a) =
          MvPolynomial.C c * sextic + sexticRemainder a := by
      intro σ
      rw [map_add, map_mul, MvPolynomial.rename_C, sextic_symmetric σ,
        sexticRemainder_symmetric a σ]
    have hPhom : (MvPolynomial.C c * sextic + sexticRemainder a).IsHomogeneous 6 :=
      (sextic_homogeneous.C_mul c).add (sexticRemainder_homogeneous a)
    have hdeg : (MvPolynomial.C c * sextic + sexticRemainder a).totalDegree = 6 :=
      hPhom.totalDegree hPne
    refine ⟨?_, ?_⟩
    · refine ⟨hPne, hPsymm, ?_, ?_, ?_⟩
      · rw [hdeg]
        exact hPhom
      · refine ⟨MvPolynomial.C c * (d (0 : Fin 2) * d (1 : Fin 2)), ?_⟩
        rw [hproj]
        ring
      · intro _
        exact hprojne
    · intro F hF
      rw [hdeg]
      exact six_le_totalDegree_of_admissible_true hF

lemma false_minimizer_iff {P : Poly 4} : IsMinimizer false P ↔
    ∃ c : ℚ, c ≠ 0 ∧ P = MvPolynomial.C c * cubic := by
  constructor
  · exact false_minimizer_eq_C_mul_cubic
  · rintro ⟨c, hc, rfl⟩
    exact isMinimizer_false_C_mul_cubic hc
end Task

theorem Task.claim_holds : OMA.S_mo_175804.Claim := by
  constructor
  · intro P
    exact Task.false_minimizer_iff
  · intro P
    exact Task.true_minimizer_iff

theorem OMA.solution : type_of% @OMA.S_mo_175804.main := Task.claim_holds
