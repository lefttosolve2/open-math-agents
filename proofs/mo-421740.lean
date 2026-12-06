import OMAStatements.S_mo_421740

/-!
# Disproof of MathOverflow 421740

Counterexample: the trivial square-zero extension `SzExt = ℚ ⊕ (ℕ →₀ ℚ)`, where
multiplication is `(a, v) * (b, w) = (a * b, a • w + b • v)`. Every element with
`a ≠ 0` is a unit, so any proper finitely generated ideal `I ≠ ⊤` lies in
`{0} × V_I` for a finite-dimensional `ℚ`-subspace `V_I ⊆ ℕ →₀ ℚ`. Hence every
antitone sequence of finitely generated ideals stabilizes, yet the chain
`J n = {(0, v) | ∀ k < n, v k = 0}` is strictly decreasing, refuting `IsArtinianRing`.
-/

namespace OMA.P_mo_421740

open OMA.S_mo_421740

private structure SzExt where
  fst : ℚ
  snd : ℕ →₀ ℚ

private lemma SzExt.ext {a b : SzExt} (hf : a.fst = b.fst) (hs : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

private instance : Zero SzExt := ⟨⟨0, 0⟩⟩
private instance : One SzExt := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add SzExt := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private noncomputable instance : Neg SzExt := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private noncomputable instance : Sub SzExt := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private noncomputable instance : Mul SzExt :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

private noncomputable instance : CommRing SzExt where
  add_assoc _ _ _ := SzExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SzExt.ext (zero_add _) (zero_add _)
  add_zero _ := SzExt.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := SzExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SzExt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := SzExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := SzExt.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    simp only [smul_add, mul_smul]
    rw [smul_comm c.fst a.fst, smul_comm c.fst b.fst]
    abel)
  zero_mul a := SzExt.ext (zero_mul _) (by
    change (0 : ℚ) • a.snd + a.fst • (0 : ℕ →₀ ℚ) = 0; simp)
  mul_zero a := SzExt.ext (mul_zero _) (by
    change a.fst • (0 : ℕ →₀ ℚ) + (0 : ℚ) • a.snd = 0; simp)
  one_mul a := SzExt.ext (one_mul _) (by
    change (1 : ℚ) • a.snd + a.fst • (0 : ℕ →₀ ℚ) = a.snd; simp)
  mul_one a := SzExt.ext (mul_one _) (by
    change a.fst • (0 : ℕ →₀ ℚ) + (1 : ℚ) • a.snd = a.snd; simp)
  left_distrib a b c := SzExt.ext (mul_add _ _ _) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    simp only [smul_add, add_smul]
    abel)
  right_distrib a b c := SzExt.ext (add_mul _ _ _) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    simp only [smul_add, add_smul]
    abel)
  mul_comm a b := SzExt.ext (mul_comm _ _) (by
    change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
    exact add_comm _ _)

private lemma fst_eq_zero_of_ne_top {I : Ideal SzExt} (hI : I ≠ ⊤) {x : SzExt} (hx : x ∈ I) :
    x.fst = 0 := by
  by_contra hne
  let y : SzExt := ⟨x.fst⁻¹, -(x.fst⁻¹ * x.fst⁻¹) • x.snd⟩
  have hyx : y * x = 1 := by
    refine SzExt.ext ?_ ?_
    · change x.fst⁻¹ * x.fst = 1
      exact inv_mul_cancel₀ hne
    · change x.fst⁻¹ • x.snd + x.fst • (-(x.fst⁻¹ * x.fst⁻¹) • x.snd) = 0
      rw [smul_smul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, neg_smul,
        add_neg_cancel]
  have h1 : (1 : SzExt) ∈ I := hyx ▸ I.mul_mem_left y hx
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

private def idealSub (I : Ideal SzExt) : Submodule ℚ (ℕ →₀ ℚ) where
  carrier := {v | (⟨0, v⟩ : SzExt) ∈ I}
  zero_mem' := by
    have hz : (⟨0, 0⟩ : SzExt) = 0 := rfl
    rw [Set.mem_ofPred_eq, hz]
    exact I.zero_mem
  add_mem' {v w} hv hw := by
    have ha : (⟨0, v + w⟩ : SzExt) = ⟨0, v⟩ + ⟨0, w⟩ := SzExt.ext (add_zero 0).symm rfl
    rw [Set.mem_ofPred_eq, ha]
    exact I.add_mem hv hw
  smul_mem' c v hv := by
    have hmul : (⟨c, 0⟩ : SzExt) * ⟨0, v⟩ = ⟨0, c • v⟩ := SzExt.ext (mul_zero c) (by
      change c • v + (0 : ℚ) • (0 : ℕ →₀ ℚ) = c • v
      simp)
    rw [Set.mem_ofPred_eq, ← hmul]
    exact I.mul_mem_left ⟨c, 0⟩ hv

private lemma ideal_eq_of_sub_eq {I J : Ideal SzExt} (hI : I ≠ ⊤) (hJ : J ≠ ⊤)
    (hsub : idealSub I = idealSub J) : I = J := by
  ext x
  constructor
  · intro hx
    have h0 : x.fst = 0 := fst_eq_zero_of_ne_top hI hx
    have hmem : x.snd ∈ idealSub I := by
      change (⟨0, x.snd⟩ : SzExt) ∈ I
      have heq : (⟨0, x.snd⟩ : SzExt) = x := SzExt.ext h0.symm rfl
      rwa [heq]
    rw [hsub] at hmem
    have heq : x = ⟨0, x.snd⟩ := SzExt.ext h0 rfl
    rw [heq]
    exact hmem
  · intro hx
    have h0 : x.fst = 0 := fst_eq_zero_of_ne_top hJ hx
    have hmem : x.snd ∈ idealSub J := by
      change (⟨0, x.snd⟩ : SzExt) ∈ J
      have heq : (⟨0, x.snd⟩ : SzExt) = x := SzExt.ext h0.symm rfl
      rwa [heq]
    rw [← hsub] at hmem
    have heq : x = ⟨0, x.snd⟩ := SzExt.ext h0 rfl
    rw [heq]
    exact hmem

private lemma finite_idealSub_of_fg {I : Ideal SzExt} (hI : I ≠ ⊤) (hfg : I.FG) :
    Module.Finite ℚ (idealSub I) := by
  obtain ⟨s, hs⟩ := hfg
  let W : Submodule ℚ (ℕ →₀ ℚ) := Submodule.span ℚ (s.image SzExt.snd : Set (ℕ →₀ ℚ))
  have hle : idealSub I ≤ W := by
    intro v hv
    have hvI : (⟨0, v⟩ : SzExt) ∈ Ideal.span (s : Set SzExt) := by
      rwa [hs]
    have hprop : ∀ x ∈ Ideal.span (s : Set SzExt), x.fst = 0 ∧ x.snd ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro g hg
        have hgI : g ∈ I := hs ▸ Ideal.subset_span hg
        exact ⟨fst_eq_zero_of_ne_top hI hgI,
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))⟩
      · exact ⟨rfl, W.zero_mem⟩
      · rintro a b _ _ ⟨ha0, haW⟩ ⟨hb0, hbW⟩
        exact ⟨by change a.fst + b.fst = 0; rw [ha0, hb0, add_zero], W.add_mem haW hbW⟩
      · rintro r a _ ⟨ha0, haW⟩
        refine ⟨by change r.fst * a.fst = 0; rw [ha0, mul_zero], ?_⟩
        change r.fst • a.snd + a.fst • r.snd ∈ W
        rw [ha0, zero_smul, add_zero]
        exact W.smul_mem r.fst haW
    exact (hprop ⟨0, v⟩ hvI).2
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Finset.finite_toSet _)
  let subW : Submodule ℚ W := (idealSub I).comap W.subtype
  have heq : idealSub I ≃ₗ[ℚ] subW :=
    { toFun := fun ⟨v, hv⟩ => ⟨⟨v, hle hv⟩, hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact Module.Finite.equiv heq.symm

private def tailIdeal (n : ℕ) : Ideal SzExt where
  carrier := {x | x.fst = 0 ∧ ∀ k < n, x.snd k = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨by change a.fst + b.fst = 0; rw [ha.1, hb.1, add_zero],
    fun k hk => by
      change (a.snd + b.snd) k = 0
      rw [Finsupp.add_apply, ha.2 k hk, hb.2 k hk, add_zero]⟩
  smul_mem' r {a} ha := ⟨by change r.fst * a.fst = 0; rw [ha.1, mul_zero], fun k hk => by
    change (r.fst • a.snd + a.fst • r.snd) k = 0
    rw [ha.1, zero_smul, add_zero, Finsupp.coe_smul, Pi.smul_apply, ha.2 k hk, smul_zero]⟩

private lemma tailIdeal_strictAnti (n : ℕ) : tailIdeal (n + 1) < tailIdeal n := by
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    exact ⟨hx.1, fun k hk => hx.2 k (Nat.lt_succ_of_lt hk)⟩
  · intro heq
    let e : SzExt := ⟨0, Finsupp.single n 1⟩
    have hin : e ∈ tailIdeal n := ⟨rfl, fun k hk => Finsupp.single_eq_of_ne hk.ne⟩
    have hout : e ∈ tailIdeal (n + 1) := heq ▸ hin
    have h1 := hout.2 n (Nat.lt_succ_self n)
    simp [e] at h1

end OMA.P_mo_421740

open OMA.S_mo_421740 OMA.P_mo_421740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421740.main) := by
  classical
  intro hmain
  have hdcc : ∀ I : ℕ → Ideal SzExt, Antitone I → (∀ n, (I n).FG) →
      ∃ n, ∀ m ≥ n, I m = I n := by
    intro I hanti hfg
    by_cases hall : ∀ n, I n = ⊤
    · exact ⟨0, fun m _ => by rw [hall m, hall 0]⟩
    · push Not at hall
      obtain ⟨n0, hn0⟩ := hall
      have hne : ∀ m ≥ n0, I m ≠ ⊤ := fun m hm htop =>
        hn0 (eq_top_iff.mpr (htop ▸ hanti hm))
      have : Module.Finite ℚ (idealSub (I n0)) := finite_idealSub_of_fg hn0 (hfg n0)
      let f : ℕ → ℕ := fun k => Module.finrank ℚ (idealSub (I (n0 + k)))
      have hex : ∃ m : ℕ, ∃ k : ℕ, f k = m := ⟨f 0, 0, rfl⟩
      obtain ⟨k0, hk0⟩ := Nat.find_spec hex
      have hk0_min : ∀ m : ℕ, f k0 ≤ f m := fun m => hk0.symm ▸ Nat.find_min' hex ⟨m, rfl⟩
      refine ⟨n0 + k0, fun m hm => ?_⟩
      have hm_le : I m ≤ I (n0 + k0) := hanti hm
      have hsub_le : idealSub (I m) ≤ idealSub (I (n0 + k0)) :=
        fun v hv => hm_le hv
      have hle_n0 : idealSub (I (n0 + k0)) ≤ idealSub (I n0) :=
        fun v hv => hanti (Nat.le_add_right n0 k0) hv
      have : Module.Finite ℚ (idealSub (I (n0 + k0))) :=
        finite_idealSub_of_fg (hne (n0 + k0) (Nat.le_add_right n0 k0)) (hfg (n0 + k0))
      have hfin_eq : Module.finrank ℚ (idealSub (I m)) =
          Module.finrank ℚ (idealSub (I (n0 + k0))) := by
        have hle1 : Module.finrank ℚ (idealSub (I m)) ≤
            Module.finrank ℚ (idealSub (I (n0 + k0))) :=
          Submodule.finrank_mono hsub_le
        have hm_eq : m = n0 + (m - n0) := by omega
        have hle2 : Module.finrank ℚ (idealSub (I (n0 + k0))) ≤
            Module.finrank ℚ (idealSub (I m)) := by
          have h := hk0_min (m - n0)
          dsimp only [f] at h
          rwa [← hm_eq] at h
        omega
      have hsub_eq : idealSub (I m) = idealSub (I (n0 + k0)) :=
        Submodule.eq_of_le_of_finrank_eq hsub_le hfin_eq
      exact ideal_eq_of_sub_eq (hne m (by omega)) (hne (n0 + k0) (Nat.le_add_right n0 k0)) hsub_eq
  have hart : IsArtinianRing SzExt := hmain SzExt hdcc
  have hwf : WellFounded ((· < ·) : Ideal SzExt → Ideal SzExt → Prop) := hart.wf
  have ⟨k, hk⟩ : ∃ k : ℕ, ∀ m : ℕ, ¬ (tailIdeal m < tailIdeal k) := by
    by_contra! hall
    have hrec : ∀ J : Ideal SzExt, (∃ k, tailIdeal k = J) → False := fun J =>
      hwf.induction (C := fun J => (∃ k, tailIdeal k = J) → False) J fun J ih ⟨k, hk⟩ => by
        subst hk
        obtain ⟨m, hm⟩ := hall k
        exact ih (tailIdeal m) hm ⟨m, rfl⟩
    exact hrec (tailIdeal 0) ⟨0, rfl⟩
  exact hk (k + 1) (tailIdeal_strictAnti k)
