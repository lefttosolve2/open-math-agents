import OMAStatements.S_arxiv_2607_25979

-- Problem: Carrier ideals, tail obstructions, and remainder traces for ladder-system spaces
-- Upstream: formal-conjectures statements/arxiv-2607.25979.lean:0 (declaration OMA.S_arxiv_2607_25979.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace Arxiv2607_25979_Proof

open Set Order Ordinal Cardinal OMA.S_arxiv_2607_25979

noncomputable section

private lemma omega1_eq : (ω₁ : Ordinal.{0}) = (ℵ_ 1).ord :=
  (Cardinal.ord_aleph 1).symm

private lemma isSuccLimit_omega1 : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := by
  rw [omega1_eq]
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma omega1_cof : (ω₁ : Ordinal.{0}).cof = ℵ_ 1 := by
  rw [omega1_eq]
  exact Cardinal.isRegular_aleph_one.cof_ord

private lemma cof_countableOrdinal_ne_aleph0 : Order.cof CountableOrdinal ≠ ℵ₀ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, omega1_cof]
  intro h
  have h1 : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1, 0} (ℵ_ 1) := by
    simp
  rw [h] at h1
  exact lt_irrefl _ h1

private def zeroCO : CountableOrdinal :=
  ⟨0, isSuccLimit_omega1.bot_lt⟩

private def succCO (x : CountableOrdinal) : CountableOrdinal :=
  ⟨x.val + 1, isSuccLimit_omega1.add_one_lt x.2⟩

private lemma lt_succCO (x : CountableOrdinal) : x < succCO x := by
  change x.val < x.val + 1
  exact Order.lt_succ x.val

private lemma succCO_injective : Function.Injective succCO := by
  intro x y h
  apply Subtype.ext
  have hval : x.val + 1 = y.val + 1 := congrArg Subtype.val h
  exact Order.succ_injective hval

private lemma not_isSuccLimit_succCO (x : CountableOrdinal) :
    ¬ Order.IsSuccLimit (succCO x).val := by
  change ¬ Order.IsSuccLimit (Order.succ x.val)
  exact Order.not_isSuccLimit_succ x.val

private lemma omega0_lt_omega1 : (ω : Ordinal.{0}) < ω₁ := by
  simp

private def omega0CO : CountableOrdinal :=
  ⟨ω, omega0_lt_omega1⟩

private def natCO (n : ℕ) : CountableOrdinal :=
  ⟨(n : Ordinal.{0}), (Ordinal.natCast_lt_omega0 n).trans omega0_lt_omega1⟩

private lemma mk_countableOrdinal :
    #CountableOrdinal = Cardinal.lift.{1, 0} (ℵ_ 1) := by
  rw [Cardinal.mk_Iio_ordinal, omega1_eq, Cardinal.card_ord]

private lemma countable_Iio (a : CountableOrdinal) : Countable (Set.Iio a) := by
  have heq : (Set.Iio a) ≃ (Set.Iio a.val) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp x.2) (Set.mem_Iio.mp a.2))⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : #(Set.Iio a) ≤ ℵ₀ := by
    rw [Cardinal.mk_congr heq, Cardinal.mk_Iio_ordinal]
    have hlt : a.val.card < ℵ_ 1 := by
      have ha : a.val < (ℵ_ 1).ord := by
        rw [← omega1_eq]
        exact a.2
      exact Cardinal.lt_ord.mp ha
    have hle : a.val.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp hlt
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.{1, 0}.mpr hle
  exact Cardinal.mk_le_aleph0_iff.mp hcard

private lemma countable_Iic (a : CountableOrdinal) : Countable (Set.Iic a) := by
  have hsub : Set.Iic a ⊆ Set.Iio (succCO a) := fun x hx => lt_of_le_of_lt hx (lt_succCO a)
  have : Countable (Set.Iio (succCO a)) := countable_Iio (succCO a)
  exact (Set.inclusion_injective hsub).countable

private lemma iSup_nat_lt_omega1 (f : ℕ → CountableOrdinal) :
    (⨆ n : ℕ, (f n).val) < ω₁ := by
  apply Ordinal.iSup_lt_of_lt_cof
  · rw [omega1_cof, Cardinal.mk_denumerable]
    exact Cardinal.aleph0_lt_aleph_one
  · intro n
    exact (f n).2

private lemma exists_strict_upper_bound_countable {ι : Type*} [Countable ι]
    (f : ι → CountableOrdinal) : ∃ b : CountableOrdinal, ∀ i, f i < b := by
  by_cases hne : Nonempty ι
  · rcases exists_surjective_nat ι with ⟨e, he⟩
    let g : ℕ → CountableOrdinal := fun n => f (e n)
    have hlt : (⨆ n : ℕ, (g n).val) < ω₁ := iSup_nat_lt_omega1 g
    let s : CountableOrdinal := ⟨⨆ n : ℕ, (g n).val, hlt⟩
    refine ⟨succCO s, fun i => ?_⟩
    rcases he i with ⟨n, rfl⟩
    have hbdd : BddAbove (Set.range fun k : ℕ => (g k).val) :=
      ⟨ω₁, by rintro _ ⟨k, rfl⟩; exact le_of_lt (g k).2⟩
    have hle : (g n).val ≤ s.val := le_ciSup hbdd n
    exact lt_of_le_of_lt hle (lt_succCO s)
  · refine ⟨zeroCO, fun i => False.elim (hne ⟨i⟩)⟩

private lemma exists_limit_closure (step : CountableOrdinal → CountableOrdinal)
    (hstep : ∀ x, x < step x) (x₀ : CountableOrdinal) :
    ∃ α : CountableOrdinal,
      x₀ < α ∧ Order.IsSuccLimit α.val ∧
      (∀ γ < α, ∃ β < α, γ < β ∧ step β < α) := by
  let u : ℕ → CountableOrdinal := Nat.rec x₀ (fun _ prev => step prev)
  have hu_strict : StrictMono u :=
    strictMono_nat_of_lt_succ (fun n => hstep (u n))
  have hlt : (⨆ n : ℕ, (u n).val) < ω₁ := iSup_nat_lt_omega1 u
  let α : CountableOrdinal := ⟨⨆ n : ℕ, (u n).val, hlt⟩
  have hbdd : BddAbove (Set.range fun k : ℕ => (u k).val) :=
    ⟨ω₁, by rintro _ ⟨k, rfl⟩; exact le_of_lt (u k).2⟩
  have hu_le : ∀ n, u n ≤ α := fun n => le_ciSup hbdd n
  have hu_lt : ∀ n, u n < α := fun n => lt_of_lt_of_le (hu_strict (Nat.lt_succ_self n)) (hu_le (n + 1))
  have hbelow : ∀ γ < α, ∃ n, γ < u n := by
    intro γ hγα
    by_contra hall
    push Not at hall
    have hle : α.val ≤ γ.val := ciSup_le fun n => hall n
    exact not_lt_of_ge hle hγα
  have hlim : Order.IsSuccLimit α.val := by
    rw [Order.isSuccLimit_iff]
    refine ⟨fun hmin => hmin.not_lt (hu_lt 0), fun b hb => ?_⟩
    rcases hbelow ⟨b, lt_trans hb.lt α.2⟩ hb.lt with ⟨n, hn⟩
    exact hb.2 hn (hu_lt n)
  refine ⟨α, hu_lt 0, hlim, ?_⟩
  intro γ hγα
  rcases hbelow γ hγα with ⟨n, hn⟩
  exact ⟨u n, hu_lt n, hn, hu_lt (n + 1)⟩

private lemma isClub_of_limit_closed (S : Set CountableOrdinal)
    (hlim : ∀ a : CountableOrdinal,
      Order.IsSuccLimit a.val → (∀ γ < a, ∃ x ∈ S, γ < x ∧ x < a) → a ∈ S)
    (hcof : IsCofinal S) : IsClub S := by
  refine ⟨?_, hcof⟩
  intro d hdS hdne _ a hlub
  by_cases ha : a ∈ d
  · exact hdS ha
  · have hbelow : ∀ γ < a, ∃ x ∈ d, γ < x ∧ x < a := by
      intro γ hγa
      have hnotub : ¬ (γ ∈ upperBounds d) := fun hub => not_lt_of_ge (hlub.2 hub) hγa
      simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
      rcases hnotub with ⟨x, hxd, hγx⟩
      have hxa : x < a := lt_of_le_of_ne (hlub.1 hxd) (fun h => ha (h ▸ hxd))
      exact ⟨x, hxd, hγx, hxa⟩
    have halim : Order.IsSuccLimit a.val := by
      rw [Order.isSuccLimit_iff]
      refine ⟨fun hmin => ?_, fun b hb => ?_⟩
      · rcases hdne with ⟨x, hxd⟩
        have hxa : x < a := lt_of_le_of_ne (hlub.1 hxd) (fun h => ha (h ▸ hxd))
        exact hmin.not_lt hxa
      · rcases hbelow ⟨b, lt_trans hb.lt a.2⟩ hb.lt with ⟨x, _, hbx, hxa⟩
        exact hb.2 hbx hxa
    exact hlim a halim (fun γ hγa =>
      let ⟨x, hxd, h1, h2⟩ := hbelow γ hγa
      ⟨x, hdS hxd, h1, h2⟩)

private lemma isClub_Ici (b : CountableOrdinal) : IsClub (Set.Ici b) := by
  refine ⟨?_, fun x => ⟨max x b, le_max_right x b, le_max_left x b⟩⟩
  intro d hd hdne _ a hlub
  rcases hdne with ⟨x, hxd⟩
  exact le_trans (hd hxd) (hlub.1 hxd)

private lemma diamond_surj_nat_fun (hD : Diamond) :
    ∃ e : CountableOrdinal → (ℕ → ℕ), Function.Surjective e := by
  rcases hD with ⟨guess, hguess⟩
  let decodeSet : Set CountableOrdinal → Set ℕ := fun G => {n | natCO n ∈ G}
  have hsurjSet : Function.Surjective (fun a => decodeSet (guess a)) := by
    intro B
    let A : Set CountableOrdinal := {x | ∃ n : ℕ, x = natCO n ∧ n ∈ B}
    have hstat := hguess A
    rcases hstat (isClub_Ici omega0CO) with ⟨a, hga, haω⟩
    refine ⟨a, ?_⟩
    ext n
    simp only [decodeSet, Set.mem_ofPred_eq] at *
    rw [hga]
    constructor
    · rintro ⟨⟨k, hk, hkB⟩, _⟩
      have hkn : (n : Ordinal.{0}) = (k : Ordinal.{0}) := congrArg Subtype.val hk
      have heq : n = k := Nat.cast_inj.mp hkn
      exact heq ▸ hkB
    · intro hnB
      refine ⟨⟨n, rfl, hnB⟩, ?_⟩
      exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n) haω
  let emb : (ℕ → ℕ) → Set ℕ := fun f => {m | ∃ n, m = Nat.pair n (f n)}
  have hemb_inj : Function.Injective emb := by
    intro f₁ f₂ h
    funext n
    have hmem : Nat.pair n (f₁ n) ∈ emb f₂ := h ▸ ⟨n, rfl⟩
    rcases hmem with ⟨n', hn'⟩
    have hpair : (n, f₁ n) = (n', f₂ n') := by
      have := congrArg Nat.unpair hn'
      simpa [Nat.unpair_pair] using this
    rcases Prod.mk.inj hpair with ⟨rfl, h2⟩
    exact h2
  refine ⟨fun a => Function.invFun emb (decodeSet (guess a)), ?_⟩
  intro f
  rcases hsurjSet (emb f) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  dsimp only at ha ⊢
  rw [ha]
  exact Function.leftInverse_invFun hemb_inj f

private lemma equiv_prod_self :
    Nonempty (CountableOrdinal ≃ CountableOrdinal × CountableOrdinal) := by
  rw [← Cardinal.eq]
  simp only [Cardinal.mk_prod, Cardinal.lift_id, mk_countableOrdinal]
  have hge : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1, 0} (ℵ_ 1) := by
    simp
  exact (Cardinal.mul_eq_self hge).symm

private lemma equiv_prod_nat :
    Nonempty (CountableOrdinal × ℕ ≃ CountableOrdinal) := by
  rw [← Cardinal.eq]
  simp only [Cardinal.mk_prod, Cardinal.lift_uzero, mk_countableOrdinal, Cardinal.mk_denumerable,
    Cardinal.lift_aleph0]
  have hge : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1, 0} (ℵ_ 1) := by
    simp
  exact Cardinal.mul_eq_left hge hge (ne_of_gt Cardinal.aleph0_pos)

private lemma exists_unbounded_fiber (φ : CountableOrdinal ≃ CountableOrdinal × CountableOrdinal)
    (x γ : CountableOrdinal) : ∃ z : CountableOrdinal, γ < z ∧ (φ z).1 = x := by
  by_contra hall
  push Not at hall
  have hmem : ∀ y : CountableOrdinal, φ.symm (x, y) ∈ Set.Iic γ := by
    intro y
    change φ.symm (x, y) ≤ γ
    by_contra hlt
    push Not at hlt
    exact hall (φ.symm (x, y)) hlt (by simp)
  have hinj : Function.Injective (fun y : CountableOrdinal =>
      (⟨φ.symm (x, y), hmem y⟩ : Set.Iic γ)) := by
    intro y₁ y₂ h
    have h1 : φ.symm (x, y₁) = φ.symm (x, y₂) := congrArg Subtype.val h
    exact (Prod.mk.inj (φ.symm.injective h1)).2
  have hle : #CountableOrdinal ≤ #(Set.Iic γ) := Cardinal.mk_le_of_injective hinj
  have hcnt : #(Set.Iic γ) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (countable_Iic γ)
  have hlt : (ℵ₀ : Cardinal.{1}) < #CountableOrdinal := by
    rw [mk_countableOrdinal]
    simp
  exact not_lt_of_ge (hle.trans hcnt) hlt

private lemma build_ladder (α : CountableOrdinal) (hlim : Order.IsSuccLimit α.val)
    (P : CountableOrdinal → ℕ → Prop)
    (hP : ∀ γ < α, ∀ r : ℕ, ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ β < α ∧ P β r) :
    ∃ ℓ : ℕ → CountableOrdinal,
      StrictMono ℓ ∧ (∀ r, ℓ r < α) ∧ (∀ b < α, ∃ r, b < ℓ r) ∧
      (∀ r, ¬ Order.IsSuccLimit (ℓ r).val) ∧ (∀ r, P (ℓ r) r) := by
  have : Countable (Set.Iio α) := countable_Iio α
  have hzero_lt : zeroCO < α := hlim.bot_lt
  have : Nonempty (Set.Iio α) := ⟨⟨zeroCO, hzero_lt⟩⟩
  rcases exists_surjective_nat (Set.Iio α) with ⟨enum, henum⟩
  let step : ∀ (r : ℕ) (γ : CountableOrdinal), γ < α →
      { β : CountableOrdinal // ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ β < α ∧ P β r } :=
    fun r γ hγ =>
      let h := hP γ hγ r
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let seq : (r : ℕ) → { β : CountableOrdinal // ¬ Order.IsSuccLimit β.val ∧ β < α ∧ P β r } :=
    Nat.rec
      (let s := step 0 (enum 0).1 (enum 0).2
       ⟨s.1, s.2.1, s.2.2.2.1, s.2.2.2.2⟩)
      (fun r prev =>
       let γ := max prev.1 (enum (r + 1)).1
       have hγ : γ < α := max_lt prev.2.2.1 (enum (r + 1)).2
       let s := step (r + 1) γ hγ
       ⟨s.1, s.2.1, s.2.2.2.1, s.2.2.2.2⟩)
  let ℓ : ℕ → CountableOrdinal := fun r => (seq r).1
  have hstrict : StrictMono ℓ := by
    apply strictMono_nat_of_lt_succ
    intro r
    have hspec := (step (r + 1) (max (seq r).1 (enum (r + 1)).1)
      (max_lt (seq r).2.2.1 (enum (r + 1)).2)).2.2.1
    exact lt_of_le_of_lt (le_max_left _ _) hspec
  have hbelow : ∀ r, ℓ r < α := fun r => (seq r).2.2.1
  have hiso : ∀ r, ¬ Order.IsSuccLimit (ℓ r).val := fun r => (seq r).2.1
  have hPℓ : ∀ r, P (ℓ r) r := fun r => (seq r).2.2.2
  have hcof : ∀ b < α, ∃ r, b < ℓ r := by
    intro b hb
    rcases henum ⟨b, hb⟩ with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    cases r with
    | zero =>
      have hspec := (step 0 (enum 0).1 (enum 0).2).2.2.1
      have hbe : b = (enum 0).1 := (congrArg Subtype.val hr).symm
      rw [hbe]
      exact hspec
    | succ r =>
      have hspec := (step (r + 1) (max (seq r).1 (enum (r + 1)).1)
        (max_lt (seq r).2.2.1 (enum (r + 1)).2)).2.2.1
      have hbe : b = (enum (r + 1)).1 := (congrArg Subtype.val hr).symm
      rw [hbe]
      exact lt_of_le_of_lt (le_max_right _ _) hspec
  exact ⟨ℓ, hstrict, hbelow, hcof, hiso, hPℓ⟩

end

end Arxiv2607_25979_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25979.main := by
  classical
  intro hD
  open Set Order Ordinal Cardinal OMA.S_arxiv_2607_25979 Arxiv2607_25979_Proof in
  rcases Arxiv2607_25979_Proof.diamond_surj_nat_fun hD with ⟨e, he⟩
  rcases hD with ⟨guess, hguess⟩
  rcases Arxiv2607_25979_Proof.equiv_prod_self with ⟨φ⟩
  rcases Arxiv2607_25979_Proof.equiv_prod_nat with ⟨ψ⟩
  let F : OMA.S_arxiv_2607_25979.CountableOrdinal → (ℕ → ℕ) := fun β =>
    if h : ∃ z, β = Arxiv2607_25979_Proof.succCO z
    then e (φ (Classical.choose h)).1
    else fun _ => 0
  have hF_succ : ∀ z, F (Arxiv2607_25979_Proof.succCO z) = e (φ z).1 := by
    intro z
    have hex : ∃ w, Arxiv2607_25979_Proof.succCO z = Arxiv2607_25979_Proof.succCO w := ⟨z, rfl⟩
    simp only [F, dif_pos hex]
    have hzeq : Classical.choose hex = z :=
      Arxiv2607_25979_Proof.succCO_injective (Classical.choose_spec hex).symm
    rw [hzeq]
  have hF_unb : ∀ (f : ℕ → ℕ) (γ : OMA.S_arxiv_2607_25979.CountableOrdinal),
      ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ F β = f := by
    intro f γ
    rcases he f with ⟨x, rfl⟩
    rcases Arxiv2607_25979_Proof.exists_unbounded_fiber φ x γ with ⟨z, hγz, hφz⟩
    refine ⟨Arxiv2607_25979_Proof.succCO z, Arxiv2607_25979_Proof.not_isSuccLimit_succCO z,
      hγz.trans (Arxiv2607_25979_Proof.lt_succCO z), ?_⟩
    rw [hF_succ, hφz]
  let col : ℕ → OMA.S_arxiv_2607_25979.CountableOrdinal → ℕ := fun n β => F β n
  let encodeFun : (OMA.S_arxiv_2607_25979.CountableOrdinal → ℕ) →
      Set OMA.S_arxiv_2607_25979.CountableOrdinal :=
    fun c => {x | ∃ β, x = ψ (β, c β)}
  let decodeFun : Set OMA.S_arxiv_2607_25979.CountableOrdinal →
      OMA.S_arxiv_2607_25979.CountableOrdinal → ℕ :=
    fun G β => if h : ∃ m : ℕ, ψ (β, m) ∈ G then Classical.choose h else 0
  let C_ψ : Set OMA.S_arxiv_2607_25979.CountableOrdinal :=
    {α | (∀ β < α, ∀ m : ℕ, ψ (β, m) < α) ∧ (∀ x < α, (ψ.symm x).1 < α)}
  have hC_ψ_club : IsClub C_ψ := by
    apply Arxiv2607_25979_Proof.isClub_of_limit_closed
    · intro a _ hbelow
      refine ⟨?_, ?_⟩
      · intro β hβα m
        rcases hbelow β hβα with ⟨x, hxC, hβx, hxa⟩
        exact (hxC.1 β hβx m).trans hxa
      · intro y hya
        rcases hbelow y hya with ⟨x, hxC, hyx, hxa⟩
        exact (hxC.2 y hyx).trans hxa
    · intro x₀
      let step : OMA.S_arxiv_2607_25979.CountableOrdinal →
          OMA.S_arxiv_2607_25979.CountableOrdinal := fun x =>
        haveI : Countable (Set.Iio x) := Arxiv2607_25979_Proof.countable_Iio x
        let h1 := Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
          (fun p : Set.Iio x × ℕ => ψ (p.1.1, p.2))
        let h2 := Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
          (fun y : Set.Iio x => (ψ.symm y.1).1)
        max (Arxiv2607_25979_Proof.succCO x) (max (Classical.choose h1) (Classical.choose h2))
      have hstep_gt : ∀ x, x < step x := fun x =>
        lt_of_lt_of_le (Arxiv2607_25979_Proof.lt_succCO x) (le_max_left _ _)
      have hstep_1 : ∀ x, ∀ β < x, ∀ m : ℕ, ψ (β, m) < step x := by
        intro x β hβ m
        have : Countable (Set.Iio x) := Arxiv2607_25979_Proof.countable_Iio x
        have hspec := Classical.choose_spec
          (Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
            (fun p : Set.Iio x × ℕ => ψ (p.1.1, p.2)))
          (⟨β, hβ⟩, m)
        exact lt_of_lt_of_le hspec (le_trans (le_max_left _ _) (le_max_right _ _))
      have hstep_2 : ∀ x, ∀ y < x, (ψ.symm y).1 < step x := by
        intro x y hy
        have : Countable (Set.Iio x) := Arxiv2607_25979_Proof.countable_Iio x
        have hspec := Classical.choose_spec
          (Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
            (fun z : Set.Iio x => (ψ.symm z.1).1))
          ⟨y, hy⟩
        exact lt_of_lt_of_le hspec (le_trans (le_max_right _ _) (le_max_right _ _))
      rcases Arxiv2607_25979_Proof.exists_limit_closure step hstep_gt x₀ with
        ⟨α, hx₀α, _, hcl⟩
      refine ⟨α, ⟨?_, ?_⟩, le_of_lt hx₀α⟩
      · intro β hβα m
        rcases hcl β hβα with ⟨γ, _, hβγ, hstepγ⟩
        exact (hstep_1 γ β hβγ m).trans hstepγ
      · intro y hya
        rcases hcl y hya with ⟨γ, _, hyγ, hstepγ⟩
        exact (hstep_2 γ y hyγ).trans hstepγ
  have hdecode : ∀ (c : OMA.S_arxiv_2607_25979.CountableOrdinal → ℕ)
      (α : OMA.S_arxiv_2607_25979.CountableOrdinal),
      α ∈ C_ψ → guess α = encodeFun c ∩ Set.Iio α →
      ∀ β < α, decodeFun (guess α) β = c β := by
    intro c α hα hga β hβα
    have hmem : ψ (β, c β) ∈ guess α := by
      rw [hga]
      exact ⟨⟨β, rfl⟩, hα.1 β hβα (c β)⟩
    have hex : ∃ m : ℕ, ψ (β, m) ∈ guess α := ⟨c β, hmem⟩
    simp only [decodeFun, dif_pos hex]
    have hch : ψ (β, Classical.choose hex) ∈ encodeFun c ∩ Set.Iio α := by
      rw [← hga]
      exact Classical.choose_spec hex
    rcases hch.1 with ⟨β', hβ'⟩
    have hp := ψ.injective hβ'
    have h1 : β = β' := (Prod.mk.inj hp).1
    have h2 : Classical.choose hex = c β' := (Prod.mk.inj hp).2
    rw [h2, h1]
  let C_0 : Set OMA.S_arxiv_2607_25979.CountableOrdinal :=
    {α | Order.IsSuccLimit α.val ∧
      ∀ γ < α, ∀ k : ℕ, ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ β < α ∧ k ≤ col 0 β}
  have hC_0_club : IsClub C_0 := by
    apply Arxiv2607_25979_Proof.isClub_of_limit_closed
    · intro a halim hbelow
      refine ⟨halim, fun γ hγa k => ?_⟩
      rcases hbelow γ hγa with ⟨x, hxC, hγx, hxa⟩
      rcases hxC.2 γ hγx k with ⟨β, hiso, hγβ, hβx, hcol⟩
      exact ⟨β, hiso, hγβ, hβx.trans hxa, hcol⟩
    · intro x₀
      let step : OMA.S_arxiv_2607_25979.CountableOrdinal →
          OMA.S_arxiv_2607_25979.CountableOrdinal := fun x =>
        let pick : ℕ → OMA.S_arxiv_2607_25979.CountableOrdinal := fun k =>
          Classical.choose (hF_unb (fun _ => k) x)
        let h := Arxiv2607_25979_Proof.exists_strict_upper_bound_countable pick
        max (Arxiv2607_25979_Proof.succCO x) (Classical.choose h)
      have hstep_gt : ∀ x, x < step x := fun x =>
        lt_of_lt_of_le (Arxiv2607_25979_Proof.lt_succCO x) (le_max_left _ _)
      rcases Arxiv2607_25979_Proof.exists_limit_closure step hstep_gt x₀ with
        ⟨α, hx₀α, halim, hcl⟩
      refine ⟨α, ⟨halim, fun γ hγα k => ?_⟩, le_of_lt hx₀α⟩
      rcases hcl γ hγα with ⟨x, _, hγx, hstepx⟩
      let hpick := hF_unb (fun _ => k) x
      let β := Classical.choose hpick
      have hβ := Classical.choose_spec hpick
      have hβ_lt_step : β < step x := by
        have hspec := Classical.choose_spec
          (Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
            (fun j : ℕ => Classical.choose (hF_unb (fun _ => j) x))) k
        exact lt_of_lt_of_le hspec (le_max_right _ _)
      refine ⟨β, hβ.1, hγx.trans hβ.2.1, hβ_lt_step.trans hstepx, ?_⟩
      show k ≤ F β 0
      rw [hβ.2.2]
  let GoodAt : C_0 → Prop := fun a =>
    ∃ n m : ℕ, ∀ γ < a.val, ∀ k : ℕ,
      ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ β < a.val ∧
        k ≤ col n β ∧ decodeFun (guess a.val) β = m
  let nChoice : C_0 → ℕ := fun a =>
    if h : GoodAt a then Classical.choose h else 0
  let mChoice : ∀ a : C_0, GoodAt a → ℕ := fun a h =>
    Classical.choose (Classical.choose_spec h)
  have hladder_exists : ∀ a : C_0,
      ∃ ℓ : ℕ → OMA.S_arxiv_2607_25979.CountableOrdinal,
        StrictMono ℓ ∧ (∀ r, ℓ r < a.val) ∧ (∀ b < a.val, ∃ r, b < ℓ r) ∧
        (∀ r, ¬ Order.IsSuccLimit (ℓ r).val) ∧
        (∀ r, r ≤ col (nChoice a) (ℓ r)) ∧
        (∀ h : GoodAt a, ∀ r, decodeFun (guess a.val) (ℓ r) = mChoice a h) := by
    intro a
    by_cases hG : GoodAt a
    · have hspec := Classical.choose_spec (Classical.choose_spec hG)
      rcases Arxiv2607_25979_Proof.build_ladder a.val a.2.1
        (fun β r => r ≤ col (Classical.choose hG) β ∧
          decodeFun (guess a.val) β = mChoice a hG)
        (fun γ hγ r => hspec γ hγ r) with
        ⟨ℓ, hst, hbel, hcof, hiso, hP⟩
      refine ⟨ℓ, hst, hbel, hcof, hiso, ?_, ?_⟩
      · intro r
        simp only [nChoice, dif_pos hG]
        exact (hP r).1
      · intro _ r
        exact (hP r).2
    · rcases Arxiv2607_25979_Proof.build_ladder a.val a.2.1
        (fun β r => r ≤ col 0 β)
        (fun γ hγ r => a.2.2 γ hγ r) with
        ⟨ℓ, hst, hbel, hcof, hiso, hP⟩
      refine ⟨ℓ, hst, hbel, hcof, hiso, ?_, fun h => False.elim (hG h)⟩
      intro r
      simp only [nChoice, dif_neg hG]
      exact hP r
  let L : OMA.S_arxiv_2607_25979.LadderSystem :=
    { carrier := C_0
      ladder := fun a => Classical.choose (hladder_exists a)
      strict := fun a => (Classical.choose_spec (hladder_exists a)).1
      below := fun a => (Classical.choose_spec (hladder_exists a)).2.1
      cofinal := fun a => (Classical.choose_spec (hladder_exists a)).2.2.1
      isolated := fun a r hmem =>
        (Classical.choose_spec (hladder_exists a)).2.2.2.1 r hmem.1 }
  refine ⟨L, ?_⟩
  intro hSig
  let A : ℕ → Set L.carrier := fun n => {a | nChoice a = n}
  have hAcol : ∀ n, OMA.S_arxiv_2607_25979.Colorable L (A n) := by
    intro n
    refine ⟨col n, fun a ha k => ⟨k, fun r hr => ?_⟩⟩
    have hna : nChoice a = n := ha
    have hle := (Classical.choose_spec (hladder_exists a)).2.2.2.2.1 r
    rw [← hna]
    exact le_trans hr hle
  rcases hSig A hAcol with ⟨c, hc⟩
  have hnm : ∃ n₀ m₀ : ℕ, ∀ k : ℕ, ∀ γ : OMA.S_arxiv_2607_25979.CountableOrdinal,
      ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ k ≤ col n₀ β ∧ c β = m₀ := by
    by_contra hnot
    push Not at hnot
    let kfn : ℕ → ℕ → ℕ := fun n m => Classical.choose (hnot n m)
    let γfn : ℕ → ℕ → OMA.S_arxiv_2607_25979.CountableOrdinal := fun n m =>
      Classical.choose (Classical.choose_spec (hnot n m))
    have hspec : ∀ n m β, ¬ Order.IsSuccLimit β.val → γfn n m < β →
        kfn n m ≤ col n β → c β ≠ m := by
      intro n m β hiso hγ hcol
      exact Classical.choose_spec (Classical.choose_spec (hnot n m)) β hiso hγ hcol
    rcases Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
      (fun p : ℕ × ℕ => γfn p.1 p.2) with ⟨Γ, hΓ⟩
    rcases hF_unb (fun n => kfn n n) Γ with ⟨β, hiso, hΓβ, hFβ⟩
    let m := c β
    have hγm : γfn m m < β := (hΓ (m, m)).trans hΓβ
    have hcolm : kfn m m ≤ col m β := by
      show kfn m m ≤ F β m
      rw [hFβ]
    exact hspec m m β hiso hγm hcolm rfl
  rcases hnm with ⟨n₀, m₀, hnm_spec⟩
  let C_Q : Set OMA.S_arxiv_2607_25979.CountableOrdinal :=
    {α | ∀ γ < α, ∀ k : ℕ,
      ∃ β, ¬ Order.IsSuccLimit β.val ∧ γ < β ∧ β < α ∧ k ≤ col n₀ β ∧ c β = m₀}
  have hC_Q_club : IsClub C_Q := by
    apply Arxiv2607_25979_Proof.isClub_of_limit_closed
    · intro a _ hbelow γ hγa k
      rcases hbelow γ hγa with ⟨x, hxC, hγx, hxa⟩
      rcases hxC γ hγx k with ⟨β, hiso, hγβ, hβx, hcol, hcm⟩
      exact ⟨β, hiso, hγβ, hβx.trans hxa, hcol, hcm⟩
    · intro x₀
      let step : OMA.S_arxiv_2607_25979.CountableOrdinal →
          OMA.S_arxiv_2607_25979.CountableOrdinal := fun x =>
        let pick : ℕ → OMA.S_arxiv_2607_25979.CountableOrdinal := fun k =>
          Classical.choose (hnm_spec k x)
        let h := Arxiv2607_25979_Proof.exists_strict_upper_bound_countable pick
        max (Arxiv2607_25979_Proof.succCO x) (Classical.choose h)
      have hstep_gt : ∀ x, x < step x := fun x =>
        lt_of_lt_of_le (Arxiv2607_25979_Proof.lt_succCO x) (le_max_left _ _)
      rcases Arxiv2607_25979_Proof.exists_limit_closure step hstep_gt x₀ with
        ⟨α, hx₀α, _, hcl⟩
      refine ⟨α, fun γ hγα k => ?_, le_of_lt hx₀α⟩
      rcases hcl γ hγα with ⟨x, _, hγx, hstepx⟩
      let hpick := hnm_spec k x
      let β := Classical.choose hpick
      have hβ := Classical.choose_spec hpick
      have hβ_lt_step : β < step x := by
        have hspec := Classical.choose_spec
          (Arxiv2607_25979_Proof.exists_strict_upper_bound_countable
            (fun j : ℕ => Classical.choose (hnm_spec j x))) k
        exact lt_of_lt_of_le hspec (le_max_right _ _)
      exact ⟨β, hβ.1, hγx.trans hβ.2.1, hβ_lt_step.trans hstepx, hβ.2.2.1, hβ.2.2.2⟩
  have hclub_all : IsClub ((C_0 ∩ C_ψ) ∩ C_Q) :=
    (hC_0_club.inter Arxiv2607_25979_Proof.cof_countableOrdinal_ne_aleph0 hC_ψ_club).inter
      Arxiv2607_25979_Proof.cof_countableOrdinal_ne_aleph0 hC_Q_club
  rcases hguess (encodeFun c) hclub_all with ⟨α, hga, ⟨hα0, hαψ⟩, hαQ⟩
  let a : L.carrier := ⟨α, hα0⟩
  have ha_mem : a ∈ ⋃ n, A n := Set.mem_iUnion.mpr ⟨nChoice a, rfl⟩
  have hGood : GoodAt a := by
    refine ⟨n₀, m₀, fun γ hγα k => ?_⟩
    rcases hαQ γ hγα k with ⟨β, hiso, hγβ, hβα, hcol, hcm⟩
    refine ⟨β, hiso, hγβ, hβα, hcol, ?_⟩
    rw [hdecode c α hαψ hga β hβα]
    exact hcm
  have hconst : ∀ r, c (L.ladder a r) = mChoice a hGood := by
    intro r
    have hlt : L.ladder a r < α := L.below a r
    rw [← hdecode c α hαψ hga (L.ladder a r) hlt]
    exact (Classical.choose_spec (hladder_exists a)).2.2.2.2.2 hGood r
  rcases hc a ha_mem (mChoice a hGood + 1) with ⟨r₀, hr₀⟩
  have hcontra := hr₀ r₀ le_rfl
  rw [hconst r₀] at hcontra
  omega
