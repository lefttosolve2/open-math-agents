import OMAStatements.S_mo_42084

namespace MO42084

open MulAction
open scoped Nat

theorem dvd_sum_inv {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (w : X → ℕ) (hw : ∀ (g : G) (x : X), w (g • x) = w x)
    (hs : ∀ x : X, Nat.card (stabilizer G x) ∣ w x) :
    Fintype.card G ∣ ∑ x, w x := by
  classical
  let e := selfEquivSigmaOrbits G X
  have h1 : ∑ x, w x = ∑ p : (Σ ω : Quotient (orbitRel G X), orbit G ω.out), w (p.2 : X) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    rfl
  rw [h1, Fintype.sum_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  have hconst : ∀ y : orbit G ω.out, w (y : X) = w ω.out := by
    rintro ⟨y, g, rfl⟩
    exact hw g _
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨u, hu⟩ := hs ω.out
  have hidx := (stabilizer G ω.out).card_mul_index
  rw [index_stabilizer] at hidx
  rw [hu, ← mul_assoc, ← Nat.card_eq_fintype_card (α := G), ← hidx,
    ← Nat.card_eq_fintype_card (α := orbit G ω.out), Nat.card_coe_set_eq]
  exact ⟨u, by ring⟩


structure Fn (k : ℕ) where
  f : Fin (k+1) → Fin (k+1)

def Fn.equiv (k : ℕ) : Fn k ≃ (Fin (k+1) → Fin (k+1)) where
  toFun := Fn.f
  invFun := Fn.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (Fn k) := Fintype.ofEquiv _ (Fn.equiv k).symm

def conj {k : ℕ} (a : Fin (k+1)) (f : Fin (k+1) → Fin (k+1)) : Fin (k+1) → Fin (k+1) :=
  fun x => f (x - a) + a

theorem conj_comp {k : ℕ} (a : Fin (k+1)) (f g : Fin (k+1) → Fin (k+1)) :
    conj a f ∘ conj a g = conj a (f ∘ g) := by
  funext x; simp [conj]

theorem conj_conj_neg {k : ℕ} (a : Fin (k+1)) (f : Fin (k+1) → Fin (k+1)) :
    conj (-a) (conj a f) = f := by
  funext x; simp [conj]

theorem conj_neg_conj {k : ℕ} (a : Fin (k+1)) (f : Fin (k+1) → Fin (k+1)) :
    conj a (conj (-a) f) = f := by
  funext x; simp [conj]

instance (k : ℕ) : MulAction (Multiplicative (Fin (k+1))) (Fn k) where
  smul g F := ⟨conj (Multiplicative.toAdd g) F.f⟩
  one_smul F := by
    cases F with
    | mk f =>
      show Fn.mk (conj (Multiplicative.toAdd 1) f) = Fn.mk f
      congr 1
      funext x
      simp [conj]
  mul_smul g h F := by
    cases F with
    | mk f =>
      show Fn.mk (conj (Multiplicative.toAdd (g * h)) f) =
        Fn.mk (conj (Multiplicative.toAdd g) (conj (Multiplicative.toAdd h) f))
      congr 1
      funext x
      simp only [conj, toAdd_mul]
      rw [sub_add_eq_sub_sub]
      abel

theorem smul_f {k : ℕ} (g : Multiplicative (Fin (k+1))) (F : Fn k) :
    (g • F).f = conj (Multiplicative.toAdd g) F.f := rfl

def wt {k : ℕ} (F : Fn k) : ℕ :=
  Fintype.card {g : Fin (k+1) → Fin (k+1) // F.f ∘ g = g ∘ F.f}

theorem wt_smul {k : ℕ} (g : Multiplicative (Fin (k+1))) (F : Fn k) : wt (g • F) = wt F := by
  unfold wt
  rw [smul_f]
  set a := Multiplicative.toAdd g
  apply Fintype.card_congr
  exact {
    toFun := fun h => ⟨conj (-a) h.1, by
      have := congrArg (conj (-a)) h.2
      rw [← conj_comp, ← conj_comp, conj_conj_neg] at this
      exact this⟩
    invFun := fun h => ⟨conj a h.1, by
      rw [conj_comp, conj_comp, h.2]⟩
    left_inv := fun h => Subtype.ext (conj_neg_conj a h.1)
    right_inv := fun h => Subtype.ext (conj_conj_neg a h.1) }

theorem stab_dvd_wt {k : ℕ} (F : Fn k) :
    Nat.card (stabilizer (Multiplicative (Fin (k+1))) F) ∣ wt F := by
  classical
  set H := stabilizer (Multiplicative (Fin (k+1))) F
  have key : ∀ s : H, ∀ z, F.f (z + Multiplicative.toAdd (s : Multiplicative (Fin (k+1))))
      = F.f z + Multiplicative.toAdd (s : Multiplicative (Fin (k+1))) := by
    intro s z
    have hs : conj (Multiplicative.toAdd (s : Multiplicative (Fin (k+1)))) F.f = F.f :=
      congrArg Fn.f (mem_stabilizer_iff.mp s.2)
    have := congrFun hs (z + Multiplicative.toAdd (s : Multiplicative (Fin (k+1))))
    simp only [conj, add_sub_cancel_right] at this
    exact this.symm
  let Y := {g : Fin (k+1) → Fin (k+1) // F.f ∘ g = g ∘ F.f}
  let act : MulAction H Y := {
    smul := fun s y => ⟨fun x => y.1 x + Multiplicative.toAdd (s : Multiplicative (Fin (k+1))), by
      funext x
      have hy := congrFun y.2 x
      simp only [Function.comp_apply] at hy ⊢
      rw [key s, hy]⟩
    one_smul := fun y => by
      apply Subtype.ext
      funext x
      show y.1 x + Multiplicative.toAdd ((1 : H) : Multiplicative (Fin (k+1))) = y.1 x
      simp
    mul_smul := fun s t y => by
      apply Subtype.ext
      funext x
      show y.1 x + Multiplicative.toAdd ((s * t : H) : Multiplicative (Fin (k+1))) =
        (y.1 x + Multiplicative.toAdd (t : Multiplicative (Fin (k+1)))) +
          Multiplicative.toAdd (s : Multiplicative (Fin (k+1)))
      simp only [Subgroup.coe_mul, toAdd_mul]
      abel }
  have hfree : ∀ y : Y, Nat.card (stabilizer H y) ∣ 1 := by
    intro y
    have : stabilizer H y = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro s hs
      have h0 := congrArg (fun z : Y => z.1 0) (mem_stabilizer_iff.mp hs)
      change y.1 0 + Multiplicative.toAdd (s : Multiplicative (Fin (k+1))) = y.1 0 at h0
      have : Multiplicative.toAdd (s : Multiplicative (Fin (k+1))) = 0 := by
        simpa using h0
      apply Subtype.ext
      simpa using this
    rw [this, Subgroup.card_bot]
  have := dvd_sum_inv (G := H) (X := Y) (fun _ => 1) (fun _ _ => rfl) hfree
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
  rw [Nat.card_eq_fintype_card]
  convert this using 1
  exact Fintype.card_congr (Equiv.refl _)

theorem part1 (n : ℕ) (hn : 0 < n) : n ∣ OMA.S_mo_42084.cp n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcp : OMA.S_mo_42084.cp (k+1) = ∑ F : Fn k, wt F := by
    unfold OMA.S_mo_42084.cp
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun f g : Fin (k+1) → Fin (k+1) => f ∘ g = g ∘ f)), Fintype.card_sigma]
    exact (Fintype.sum_equiv (Fn.equiv k) _ _ (fun _ => rfl)).symm
  rw [hcp]
  have := dvd_sum_inv (G := Multiplicative (Fin (k+1))) (X := Fn k) wt wt_smul stab_dvd_wt
  simpa using this

open Equiv

theorem cc_eq {n : ℕ} (σ : Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ =
      Nat.card (Subgroup.centralizer ({σ} : Set (Perm (Fin n)))) := by
  unfold OMA.S_mo_42084.centralizerCard
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun τ => (Subgroup.mem_centralizer_singleton_iff).symm)

theorem cc_formula {n : ℕ} (σ : Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ = (n - σ.cycleType.sum)! * σ.cycleType.prod *
      ∏ e ∈ σ.cycleType.toFinset, (σ.cycleType.count e)! := by
  rw [cc_eq, Perm.nat_card_centralizer, Fintype.card_fin]

theorem Zdvd {N : ℕ} (c : Multiset ℕ) (hsum : c.sum ≤ N) (h2 : ∀ a ∈ c, 2 ≤ a) :
    (N - c.sum)! * c.prod * ∏ e ∈ c.toFinset, (c.count e)! ∣ N ! := by
  obtain ⟨τ, hτ⟩ := (Perm.exists_with_cycleType_iff (α := Fin N)).mpr
    ⟨by simpa using hsum, h2⟩
  have := Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({τ} : Set (Perm (Fin N))))
  rw [Perm.nat_card_centralizer, hτ, Nat.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_fin] at this
  exact this

theorem split_ms (c : Multiset ℕ) (d : ℕ) :
    c = Multiset.replicate (c.count d) d + c.filter (fun a => ¬ a = d) := by
  conv_lhs => rw [← Multiset.filter_add_not (fun a => a = d) c]
  rw [Multiset.filter_eq']

theorem split {n : ℕ} (σ : Perm (Fin n)) (d : ℕ) (hd : d ∈ σ.cycleType) :
    d * σ.cycleType.count d ≤ n ∧ ∃ r, OMA.S_mo_42084.centralizerCard σ =
      d ^ (σ.cycleType.count d) * (σ.cycleType.count d)! * r ∧
      r ∣ (n - d * σ.cycleType.count d)! := by
  classical
  rw [cc_formula]
  set c := σ.cycleType with hcdef
  set m := c.count d
  set c' := c.filter (fun a => ¬ a = d)
  have hc : c = Multiset.replicate m d + c' := split_ms c d
  have hsum : c.sum = d * m + c'.sum := by
    conv_lhs => rw [hc]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hprod : c.prod = d ^ m * c'.prod := by
    conv_lhs => rw [hc]
    rw [Multiset.prod_add, Multiset.prod_replicate]
  have hle : c.sum ≤ n := by
    have := σ.sum_cycleType_le
    simpa using this
  have hprodF : ∏ e ∈ c.toFinset, (c.count e)! = m ! * ∏ e ∈ c'.toFinset, (c'.count e)! := by
    have hdm : d ∈ c.toFinset := Multiset.mem_toFinset.mpr hd
    rw [← Finset.mul_prod_erase _ _ hdm]
    congr 1
    have h1 : ∏ e ∈ c'.toFinset, (c'.count e)! = ∏ e ∈ c.toFinset, (c'.count e)! := by
      apply Finset.prod_subset
      · exact Multiset.toFinset_subset.mpr (Multiset.filter_subset _ _)
      · intro x _ hx
        rw [Multiset.count_eq_zero.mpr (by simpa using hx)]
        rfl
    rw [h1, ← Finset.mul_prod_erase _ _ hdm, Multiset.count_filter_of_neg (by simp),
      Nat.factorial_zero, one_mul]
    apply Finset.prod_congr rfl
    intro e he
    have hne : ¬ e = d := Finset.ne_of_mem_erase he
    rw [Multiset.count_filter_of_pos (p := fun a => ¬ a = d) hne]
  refine ⟨by omega, (n - d * m - c'.sum)! * c'.prod * ∏ e ∈ c'.toFinset, (c'.count e)!, ?_, ?_⟩
  · rw [hprodF, hprod, hsum, Nat.sub_sub]
    ring
  · apply Zdvd
    · omega
    · intro a ha
      exact σ.two_le_of_mem_cycleType (Multiset.mem_of_mem_filter ha)

theorem vmono {p a b : ℕ} [Fact p.Prime] (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp ((pow_padicValNat_dvd).trans hab)

theorem vfact_mono {p a b : ℕ} [Fact p.Prime] (hab : a ≤ b) :
    padicValNat p a ! ≤ padicValNat p b ! :=
  vmono (Nat.factorial_dvd_factorial hab) (Nat.factorial_ne_zero _)

theorem aux2 (j : ℕ) : j + 2 ≤ 2 ^ (j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem aux3 (j : ℕ) : j + 3 ≤ 3 ^ (j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem aux4 (j : ℕ) : j + 4 ≤ 2 ^ (j+2) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem bound {p s u : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (h : ¬ (p ^ s * u = p ∨ (p = 2 ∧ p ^ s * u = 4))) : p * (s + 1) ≤ p ^ s * u := by
  rcases Nat.lt_or_ge u 2 with hu1 | hu2
  · have : u = 1 := by omega
    subst this
    rw [mul_one] at h ⊢
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have : s = 1 := by omega
      subst this
      simp at h
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
    rcases Nat.lt_or_ge p 3 with hp2 | hp3
    · have : p = 2 := by omega
      subst this
      have hj : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        subst this
        norm_num at h
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h4 := aux4 i
      have e : (2:ℕ) ^ (i + 1 + 2) = 2 ^ (i + 2) * 2 := by ring
      rw [e]
      omega
    · have h3 := aux3 j
      have hpow : 3 ^ (j+1) ≤ p ^ (j+1) := Nat.pow_le_pow_left hp3 _
      have e : p ^ (j + 2) = p * p ^ (j+1) := by ring
      rw [e]
      exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have h2 := aux2 j
    have hpow : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp _
    have h2' : j + 2 ≤ 2 * p ^ j := by rw [pow_succ] at h2; omega
    calc p * (j + 1 + 1) ≤ p * (2 * p ^ j) := Nat.mul_le_mul_left _ (by omega)
      _ = p ^ (j+1) * 2 := by ring
      _ ≤ p ^ (j+1) * u := Nat.mul_le_mul_left _ hu2

theorem L3 {p d m : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d) (hm : 1 ≤ m)
    (h : padicValNat p (d * m - 1)! < padicValNat p (d ^ m * m !)) :
    p ∣ d ∧ (d = p ∨ (p = 2 ∧ d = 4)) := by
  have hd0 : d ≠ 0 := by omega
  have hv : padicValNat p (d ^ m * m !) = m * padicValNat p d + padicValNat p m ! := by
    rw [padicValNat.mul (pow_ne_zero _ hd0) (Nat.factorial_ne_zero _), padicValNat.pow]
  rw [hv] at h
  obtain ⟨s, hs⟩ : ∃ s, padicValNat p d = s := ⟨_, rfl⟩
  rw [hs] at h
  have h2m : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd
  obtain ⟨D, hD⟩ : ∃ D, d * m = D := ⟨_, rfl⟩
  rw [hD] at h h2m
  have hmle : m ≤ D - 1 := by omega
  have hs1 : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    subst this
    simp only [mul_zero, zero_add] at h
    have := vfact_mono (p := p) hmle
    omega
  have hpd : p ∣ d := dvd_of_one_le_padicValNat (by omega)
  refine ⟨hpd, ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : p ^ padicValNat p d ∣ d)
  rw [hs] at hu
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hu; omega
    · exact h0
  have hb : p * (s + 1) ≤ d := by
    rw [hu]
    exact bound hp.out.two_le hs1 hu1 (by rw [← hu]; exact hne)
  have hb' : p * (s + 1) * m ≤ D := by rw [← hD]; exact Nat.mul_le_mul_right m hb
  have hms : m * 1 ≤ m * s := Nat.mul_le_mul_left m hs1
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = m * s + m := ⟨m * s + m - 1, by omega⟩
  have hpt : p * t + p = p * (s + 1) * m := by
    calc p * t + p = p * (t + 1) := by ring
      _ = p * (m * s + m) := by rw [ht]
      _ = p * (s + 1) * m := by ring
  have hp2 := hp.out.two_le
  have ht1 : p * t ≤ D - 1 := by omega
  have ht2 : m ≤ t := by omega
  have ht3 : m * s ≤ t := by omega
  have h1 : padicValNat p (p * t)! = padicValNat p t ! + t := padicValNat_factorial_mul t
  have h2 := vfact_mono (p := p) ht1
  have h3 := vfact_mono (p := p) ht2
  omega

theorem four_dvd (m : ℕ) (hm : 1 ≤ m) : 2 * 4 ^ m * m ! ∣ (4 * m)! := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (4 * m)! ∣ (4 * m + 3)! := Nat.factorial_dvd_factorial (by omega)
    have e1 : (4 * (m + 1))! = (4 * m + 3 + 1) * (4 * m + 3)! := by
      rw [show 4 * (m + 1) = 4 * m + 3 + 1 by ring]
      exact Nat.factorial_succ _
    have e2 : 2 * 4 ^ (m + 1) * (m + 1)! = (4 * m + 3 + 1) * (2 * 4 ^ m * m !) := by
      rw [Nat.factorial_succ]
      ring
    rw [e1, e2]
    exact mul_dvd_mul_left _ (ih.trans h1)

theorem part2 (n : ℕ) (hn : 0 < n) (σ : Perm (Fin n))
    (h : ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
      (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  classical
  set z := OMA.S_mo_42084.centralizerCard σ with hz
  have hz0 : z ≠ 0 := by
    rw [hz, cc_eq]
    exact Nat.card_pos.ne'
  have hzn : z ∣ n ! := by
    have := Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({σ} : Set (Perm (Fin n))))
    rw [← cc_eq, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact this
  obtain ⟨p, k, hp, hpz, hpn⟩ : ∃ p k, p.Prime ∧ p ^ k ∣ z ∧ ¬ p ^ k ∣ (n - 1)! := by
    by_contra hc
    push Not at hc
    exact h ((Nat.dvd_iff_prime_pow_dvd_dvd (n - 1)! z).mpr fun p k hp hd => hc p k hp hd)
  have := Fact.mk hp
  have hk1 : k ≤ padicValNat p z := (padicValNat_dvd_iff_le hz0).mp hpz
  have hk2 : padicValNat p (n - 1)! < k := by
    by_contra hc
    push Not at hc
    exact hpn ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mpr hc)
  have hvn : padicValNat p n ! = padicValNat p n + padicValNat p (n - 1)! := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0),
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
  have hzle := vmono (p := p) hzn (Nat.factorial_ne_zero _)
  have hpn' : p ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hcyc : ∀ d ∈ σ.cycleType, p ∣ d ∧ (d = p ∨ (p = 2 ∧ d = 4)) := by
    intro d hd
    obtain ⟨hdm, r, hzr, hr⟩ := split σ d hd
    rw [← hz] at hzr
    set m := σ.cycleType.count d
    have hm : 1 ≤ m := Multiset.count_pos.mpr hd
    have hd2 : 2 ≤ d := σ.two_le_of_mem_cycleType hd
    have h2dm : 2 * 1 ≤ d * m := Nat.mul_le_mul hd2 hm
    apply L3 hd2 hm
    have hdm0 : d ^ m * m ! ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hzr
      exact hz0 hzr
    have hA : padicValNat p z = padicValNat p (d ^ m * m !) + padicValNat p r := by
      rw [hzr, padicValNat.mul hdm0 hr0]
    have hB := vmono (p := p) hr (Nat.factorial_ne_zero _)
    have hC : (d * m - 1)! * (n - d * m)! ∣ (n - 1)! := by
      have := Nat.factorial_mul_factorial_dvd_factorial (show d * m - 1 ≤ n - 1 by omega)
      rwa [show n - 1 - (d * m - 1) = n - d * m by omega] at this
    have hC' := vmono (p := p) hC (Nat.factorial_ne_zero _)
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hC'
    omega
  by_cases h4 : p = 2 ∧ 4 ∈ σ.cycleType
  · right
    obtain ⟨rfl, h4c⟩ := h4
    refine ⟨?_, fun k hk => ?_⟩
    · obtain ⟨hdm, r, hzr, hr⟩ := split σ 4 h4c
      rw [← hz] at hzr
      set m := σ.cycleType.count 4
      have hm : 1 ≤ m := Multiset.count_pos.mpr h4c
      have h2z : 2 * z ∣ n ! := by
        have hf := Nat.factorial_mul_factorial_dvd_factorial hdm
        refine dvd_trans ?_ hf
        rw [hzr, show 2 * (4 ^ m * m ! * r) = (2 * 4 ^ m * m !) * r by ring]
        exact mul_dvd_mul (four_dvd m hm) hr
      have hv := vmono (p := 2) h2z (Nat.factorial_ne_zero _)
      rw [padicValNat.mul (by norm_num) hz0, padicValNat_self] at hv
      have h2n : 2 ≤ padicValNat 2 n := by omega
      have h22 : 2 ^ 2 ∣ n := (pow_dvd_pow 2 h2n).trans pow_padicValNat_dvd
      simpa using h22
    · rcases (hcyc k hk).2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'.2
  · left
    refine ⟨p, hp, hpn', fun k hk => ?_⟩
    rcases (hcyc k hk).2 with h' | ⟨hp2, hk4⟩
    · exact h'
    · exact absurd ⟨hp2, hk4 ▸ hk⟩ h4

end MO42084

theorem OMA.solution : type_of% @OMA.S_mo_42084.main := by
  exact ⟨MO42084.part1, MO42084.part2⟩
