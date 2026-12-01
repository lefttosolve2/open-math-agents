import OMAStatements.S_mo_470889
import Mathlib

/-!
Proof for mo-470889. (⇒) Every irreducible factor of `∏ Lᵢ` is prime, so it divides some linear
form `Lᵢ`; its total degree is then at most 1 and not 0 (it is not a unit). (⇐) Write
`p = (∏ factors) · C r`. The top homogeneous component `T f = f_{deg f}` is multiplicative on
nonzero polynomials, and `T p = p`; so `p = C r · ∏ T q` with each `T q` a nonzero linear form,
and comparing degrees gives `n` factors.
-/

namespace OMA.P_mo_470889

open MvPolynomial

variable {m : ℕ}

noncomputable def T (f : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℂ :=
  homogeneousComponent f.totalDegree f

theorem T_ne_zero (f : MvPolynomial (Fin m) ℂ) (hf : f ≠ 0) : T f ≠ 0 := by
  have hs : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hf (support_eq_empty.1 h)
  obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup f.support hs (fun s => s.sum fun _ e => e)
  intro h0
  have := congrArg (coeff d) h0
  rw [T, coeff_homogeneousComponent, coeff_zero, if_pos] at this
  · exact (mem_support_iff.1 hd) this
  · rw [totalDegree, hmax]
    rfl

theorem T_mul (f g : MvPolynomial (Fin m) ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    T (f * g) = T f * T g := by
  unfold T
  rw [totalDegree_mul_of_isDomain hf hg]
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  have key : ∀ x : (Fin m →₀ ℕ), coeff x f ≠ 0 → x.degree ≤ f.totalDegree := fun x hx =>
    le_totalDegree (mem_support_iff.2 hx)
  have key' : ∀ x : (Fin m →₀ ℕ), coeff x g ≠ 0 → x.degree ≤ g.totalDegree := fun x hx =>
    le_totalDegree (mem_support_iff.2 hx)
  split_ifs with h
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : coeff x.1 f = 0
    · simp [h1]
    by_cases h2 : coeff x.2 g = 0
    · simp [h2]
    have e1 := key _ h1
    have e2 := key' _ h2
    rw [if_pos (by omega), if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem T_C (r : ℂ) : T (C r : MvPolynomial (Fin m) ℂ) = C r := by
  simp [T]

theorem T_hom (p : MvPolynomial (Fin m) ℂ) (n : ℕ) (hp : p ≠ 0) (hh : p.IsHomogeneous n) :
    T p = p := by
  rw [T, hh.totalDegree hp, homogeneousComponent_of_mem hh, if_pos rfl]

theorem T_prod (s : Multiset (MvPolynomial (Fin m) ℂ)) (hs : ∀ q ∈ s, q ≠ 0) :
    T s.prod = (s.map T).prod ∧ s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simpa using T_C (m := m) 1
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, T_mul _ _ ha ih2, ih1]
    exact ⟨rfl, mul_ne_zero ha ih2⟩

theorem hom_prod (s : Multiset (MvPolynomial (Fin m) ℂ))
    (hs : ∀ q ∈ s, q.IsHomogeneous 1) : s.prod.IsHomogeneous (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin m) ℂ
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (hs a (Multiset.mem_cons_self a s)).mul (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq))

end OMA.P_mo_470889

open MvPolynomial OMA.P_mo_470889 in
theorem OMA.solution : type_of% @OMA.S_mo_470889.main := by
  intro m n p hp hh
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun hn => ?_, fun q hq => ?_⟩
    · subst hn
      simp
    · have hirr := UniqueFactorizationMonoid.irreducible_of_factor q hq
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hq
      obtain ⟨i, -, hi⟩ := (hirr.prime.dvd_finsetProd_iff L).1 hdvd
      have h1 := totalDegree_le_of_dvd_of_isDomain hi (hL i).1
      rw [(hL i).2.totalDegree (hL i).1] at h1
      have h0 : q.totalDegree ≠ 0 := by
        intro h0
        rw [totalDegree_eq_zero_iff_eq_C] at h0
        apply hirr.not_isUnit
        rw [h0]
        have : coeff 0 q ≠ 0 := by
          intro hc
          rw [hc, map_zero] at h0
          exact hirr.ne_zero h0
        exact isUnit_iff_eq_C_of_isReduced.2 ⟨_, isUnit_iff_ne_zero.2 this, rfl⟩
      omega
  · rintro ⟨hn0, hdeg⟩
    set s := UniqueFactorizationMonoid.factors p with hs_def
    have hsne : ∀ q ∈ s, q ≠ 0 := fun q hq => (UniqueFactorizationMonoid.irreducible_of_factor q hq).ne_zero
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp
    obtain ⟨r, hr, hur⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    rw [← hs_def, hur] at hu
    obtain ⟨hT, hprod⟩ := T_prod s hsne
    have hr0 : r ≠ 0 := hr.ne_zero
    have hp' : p = (s.map T).prod * C r := by
      calc p = T p := (T_hom p n hp hh).symm
        _ = T (s.prod * C r) := by rw [hu]
        _ = (s.map T).prod * C r := by
          rw [T_mul _ _ hprod (by simpa using hr0), hT, T_C]
    have hlin : ∀ q ∈ s.map T, q ≠ 0 ∧ q.IsHomogeneous 1 := by
      intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨T_ne_zero q0 (hsne q0 hq0), ?_⟩
      have := homogeneousComponent_isHomogeneous (σ := Fin m) (R := ℂ) q0.totalDegree q0
      unfold T
      rw [hdeg q0 hq0] at this ⊢
      exact this
    have hH : ((s.map T).prod * C r).IsHomogeneous (Multiset.card (s.map T)) := by
      have := (hom_prod (s.map T) fun q hq => (hlin q hq).2).mul (isHomogeneous_C (Fin m) r)
      simpa using this
    have hcard : Multiset.card (s.map T) = n := by
      rw [← hp'] at hH
      exact hH.inj_right hh hp
    set l := (s.map T).toList with hl
    have hlen : l.length = n := by rw [hl, Multiset.length_toList, hcard]
    have hlprod : l.prod = (s.map T).prod := by rw [hl, Multiset.prod_toList]
    have hmem : ∀ i : Fin l.length, l.get i ≠ 0 ∧ (l.get i).IsHomogeneous 1 := by
      intro i
      exact hlin _ (by rw [← Multiset.mem_toList, ← hl]; exact List.get_mem l i)
    subst hlen
    by_cases hn : l.length = 0
    · have hl0 : l = [] := List.eq_nil_of_length_eq_zero hn
      have hp1 := hn0 hn
      refine ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega), ?_⟩
      have : IsEmpty (Fin l.length) := ⟨fun i => absurd i.2 (by omega)⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      exact hp1
    · have i0 : 0 < l.length := Nat.pos_of_ne_zero hn
      refine ⟨fun i => (if (i : ℕ) = 0 then C r else 1) * l.get i, fun i => ⟨?_, ?_⟩, ?_⟩
      · dsimp only
        split_ifs
        · exact mul_ne_zero (by simpa using hr0) (hmem i).1
        · simpa using (hmem i).1
      · dsimp only
        split_ifs
        · simpa using (hmem i).2.C_mul r
        · simpa using (hmem i).2
      · rw [Finset.prod_mul_distrib]
        have e1 : ∏ i : Fin l.length, (if (i : ℕ) = 0 then (C r : MvPolynomial (Fin m) ℂ) else 1) =
            C r := by
          rw [Finset.prod_eq_single ⟨0, i0⟩]
          · simp
          · intro b _ hb
            rw [if_neg]
            intro h
            exact hb (Fin.ext h)
          · simp
        have e2 : ∏ i : Fin l.length, l.get i = l.prod := by
          rw [← List.prod_ofFn, List.ofFn_get]
        rw [e1, e2, hlprod, hp', mul_comm]
