import OMAStatements.S_mo_253275

open OMA.S_mo_253275
open scoped Cardinal

namespace OMA_mo_253275_Proof

/-! ### Part 1: Elementary lemmas for torsion-free ℤ-modules of rank 1 -/

private lemma exists_ne_zero_of_rank_one {A : Type} [AddCommGroup A]
    (hA : Module.rank ℤ A = 1) : ∃ a : A, a ≠ 0 := by
  by_contra h
  push_neg at h
  haveI : Subsingleton A := ⟨fun x y => by rw [h x, h y]⟩
  have h0 : Module.rank ℤ A = 0 := rank_subsingleton' ℤ A
  rw [h0] at hA
  exact zero_ne_one hA

private lemma dep_of_rank_one {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) (x y : A) :
    ∃ (r s : ℤ), (r ≠ 0 ∨ s ≠ 0) ∧ r • x + s • y = 0 := by
  by_contra h
  push_neg at h
  have hli : LinearIndependent ℤ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
    by_contra hne
    have h0 : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne
      intro i
      fin_cases i
      · exact hall.1
      · exact hall.2
    exact h (g 0) (g 1) h0 hg
  have hle : (2 : Cardinal) ≤ Module.rank ℤ A := by
    simpa using hli.cardinal_le_rank
  rw [hA] at hle
  norm_num at hle

private lemma dep_coprime_of_rank_one {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (r s : ℤ), IsCoprime r s ∧ r • x = s • y := by
  obtain ⟨r, s, hrs, heq⟩ := dep_of_rank_one hA x y
  have hr : r ≠ 0 := by
    intro hr0
    subst hr0
    simp only [zero_smul, zero_add] at heq
    have hs0 : s = 0 := by
      rcases smul_eq_zero.mp heq with hs | hy0
      · exact hs
      · exact absurd hy0 hy
    exact hrs.elim (fun h => h rfl) (fun h => h hs0)
  have hs : s ≠ 0 := by
    intro hs0
    subst hs0
    simp only [zero_smul, add_zero] at heq
    rcases smul_eq_zero.mp heq with hr0 | hx0
    · exact hr hr0
    · exact hx hx0
  set d : ℤ := (Int.gcd r (-s) : ℤ)
  have hd_pos : 0 < Int.gcd r (-s) := Int.gcd_pos_of_ne_zero_left (-s) hr
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨r', hr'⟩ : d ∣ r := Int.gcd_dvd_left (a := r) (b := -s)
  obtain ⟨s', hs'⟩ : d ∣ -s := Int.gcd_dvd_right (a := r) (b := -s)
  refine ⟨r', s', ?_, ?_⟩
  · have hgcd : Int.gcd r' s' = 1 := by
      have h1 : Int.gcd (d * r') (d * s') = Int.natAbs d * Int.gcd r' s' := Int.gcd_mul_left d r' s'
      rw [← hr', ← hs'] at h1
      have hnat : Int.natAbs d = Int.gcd r (-s) := Int.natAbs_natCast _
      rw [hnat] at h1
      have : Int.gcd r (-s) * 1 = Int.gcd r (-s) * Int.gcd r' s' := by linarith
      exact (Nat.mul_left_cancel hd_pos this).symm
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hgcd
  · have hmul : d • (r' • x - s' • y) = 0 := by
      rw [smul_sub, ← mul_smul, ← mul_smul, ← hr', ← hs', neg_smul, sub_neg_eq_add, heq]
    have hsub : r' • x - s' • y = 0 := by
      rcases smul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hd_ne
      · exact h0
    exact sub_eq_zero.mp hsub

private lemma injective_of_ne_zero_rank_one {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B]
    (hA : Module.rank ℤ A = 1) {f : A →ₗ[ℤ] B} (hf : f ≠ 0) :
    Function.Injective f := by
  have hex : ∃ a₀ : A, f a₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext h)
  obtain ⟨a₀, ha₀⟩ := hex
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨r, s, hrs, heq⟩ := dep_of_rank_one hA a a₀
  have hfa : f (r • a + s • a₀) = 0 := by rw [heq, map_zero]
  rw [map_add, map_smul, map_smul, ha, smul_zero, zero_add] at hfa
  have hs0 : s = 0 := (smul_eq_zero.mp hfa).resolve_right ha₀
  subst hs0
  simp only [zero_smul, add_zero] at heq
  have hr0 : r ≠ 0 := hrs.resolve_right (not_not.mpr rfl)
  exact (smul_eq_zero.mp heq).resolve_left hr0

private lemma end_rank_one_rat {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) {f : A →ₗ[ℤ] A} (hf : f ≠ 0) :
    ∃ (a b : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ ∀ x : A, b • f x = a • x := by
  have hfinj : Function.Injective f := injective_of_ne_zero_rank_one hA hf
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_rank_one hA
  have hfx₀ : f x₀ ≠ 0 := fun h => hx₀ (hfinj (h.trans (map_zero f).symm))
  obtain ⟨b, a, hcop, hrel⟩ := dep_coprime_of_rank_one hA hfx₀ hx₀
  have hb : b ≠ 0 := by
    intro hb0; subst hb0
    simp only [zero_smul] at hrel
    have ha0 : a = 0 := (smul_eq_zero.mp hrel.symm).resolve_right hx₀
    subst ha0
    exact (by norm_num : ¬ IsCoprime (0 : ℤ) 0) hcop
  have ha : a ≠ 0 := by
    intro ha0; subst ha0
    simp only [zero_smul] at hrel
    have hb0 : b = 0 := (smul_eq_zero.mp hrel).resolve_right hfx₀
    exact hb hb0
  refine ⟨a, b, ha, hb, fun x => ?_⟩
  obtain ⟨r, s, hrs, hdep⟩ := dep_of_rank_one hA x x₀
  have hr : r ≠ 0 := by
    intro hr0; subst hr0
    simp only [zero_smul, zero_add] at hdep
    have hs0 : s = 0 := (smul_eq_zero.mp hdep).resolve_right hx₀
    exact hrs.elim (fun h => h rfl) (fun h => h hs0)
  have hrx : r • x = (-s) • x₀ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hdep
  have hmul : r • (b • f x - a • x) = 0 := by
    calc r • (b • f x - a • x)
        = b • f (r • x) - a • (r • x) := by rw [smul_sub, map_smul, smul_comm r b, smul_comm r a]
      _ = b • f ((-s) • x₀) - a • ((-s) • x₀) := by rw [hrx]
      _ = (-s) • (b • f x₀ - a • x₀) := by rw [smul_sub, map_smul, smul_comm (-s) b, smul_comm (-s) a]
      _ = 0 := by rw [hrel, sub_self, smul_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hr)

/-! ### Part 2: Splitting a rank-1 summand from `C₂` via a direct summand of `B₁ × B₂` in `0 × C₂` -/

private lemma rank_prod_le_two {B₁ B₂ : Type} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module.IsTorsionFree ℤ B₁] [Module.IsTorsionFree ℤ B₂]
    (hB₁ : Module.rank ℤ B₁ = 1) (hB₂ : Module.rank ℤ B₂ = 1) :
    Module.rank ℤ (B₁ × B₂) ≤ 2 := by
  rw [Module.rank_def]
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  by_contra hlt
  push_neg at hlt
  have h3 : (3 : Cardinal) ≤ #s := by
    have h2 : (2 : Cardinal) < #s := hlt
    simpa [show (2 : Cardinal) + 1 = 3 by norm_num] using Cardinal.add_one_le_of_lt h2
  have hfin3 : ∃ f : Fin 3 → s, Function.Injective f := by
    have hne : Nonempty (Fin 3 ↪ s) := (Cardinal.le_def (Fin 3) s).mp (by simpa using h3)
    exact hne.elim fun emb => ⟨emb, emb.injective⟩
  obtain ⟨f, hf⟩ := hfin3
  let v : Fin 3 → B₁ × B₂ := fun i => (f i).1
  have hv_li : LinearIndependent ℤ v := hs.comp f hf
  -- Find two linearly independent vectors in {0} × B₂ from v 0, v 1, v 2
  have hpair : ∀ (a b c : B₁ × B₂), LinearIndependent ℤ ![a, b, c] → False := by
    intro a b c hli
    have hkill : ∀ (x y : B₁ × B₂), ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ (r • x + s • y).1 = 0 := by
      intro x y
      obtain ⟨r, s, hrs, heq⟩ := dep_of_rank_one hB₁ x.1 y.1
      exact ⟨r, s, hrs, by simpa using heq⟩
    have hcontra_two : ∀ (u w : B₁ × B₂), u.1 = 0 → w.1 = 0 → LinearIndependent ℤ ![u, w] → False := by
      intro u w hu hw hli2
      obtain ⟨r, s, hrs, heq⟩ := dep_of_rank_one hB₂ u.2 w.2
      have h0 : r • u + s • w = 0 := Prod.ext (by simp [hu, hw]) (by simpa using heq)
      have hg := Fintype.linearIndependent_iff.mp hli2 ![r, s] (by simpa [Fin.sum_univ_two] using h0)
      exact hrs.elim (fun hr => hr (hg 0)) (fun hs' => hs' (hg 1))
    by_cases ha1 : a.1 = 0
    · obtain ⟨r, s, hrs, hbc⟩ := hkill b c
      refine hcontra_two a (r • b + s • c) ha1 hbc ?_
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
      have hcomb : g 0 • a + (g 1 * r) • b + (g 1 * s) • c = 0 := by
        rw [smul_add, ← mul_smul, ← mul_smul] at hg
        simpa [add_assoc] using hg
      have hg3 := Fintype.linearIndependent_iff.mp hli ![g 0, g 1 * r, g 1 * s]
        (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
      intro i; fin_cases i
      · exact hg3 0
      · rcases hrs with hr | hs'
        · exact (mul_eq_zero.mp (hg3 1)).resolve_right hr
        · exact (mul_eq_zero.mp (hg3 2)).resolve_right hs'
    · obtain ⟨r₁, s₁, hrs₁, hab⟩ := hkill a b
      obtain ⟨r₂, s₂, hrs₂, hac⟩ := hkill a c
      have hs₁ : s₁ ≠ 0 := by
        intro h0; subst h0
        simp only [zero_smul, add_zero, Prod.smul_fst] at hab
        have hr₁ : r₁ = 0 := (smul_eq_zero.mp hab).resolve_right ha1
        exact hrs₁.elim (fun h => h hr₁) (fun h => h rfl)
      have hs₂ : s₂ ≠ 0 := by
        intro h0; subst h0
        simp only [zero_smul, add_zero, Prod.smul_fst] at hac
        have hr₂ : r₂ = 0 := (smul_eq_zero.mp hac).resolve_right ha1
        exact hrs₂.elim (fun h => h hr₂) (fun h => h rfl)
      refine hcontra_two (r₁ • a + s₁ • b) (r₂ • a + s₂ • c) hab hac ?_
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
      have hcomb : (g 0 * r₁ + g 1 * r₂) • a + (g 0 * s₁) • b + (g 1 * s₂) • c = 0 := by
        rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul] at hg
        rw [add_smul]
        abel_nf at hg ⊢
        exact hg
      have hg3 := Fintype.linearIndependent_iff.mp hli ![g 0 * r₁ + g 1 * r₂, g 0 * s₁, g 1 * s₂]
        (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (hg3 1)).resolve_right hs₁
      · exact (mul_eq_zero.mp (hg3 2)).resolve_right hs₂
  refine hpair (v 0) (v 1) (v 2) ?_
  have heq : ![v 0, v 1, v 2] = v := by
    funext i; fin_cases i <;> rfl
  rw [heq]; exact hv_li

private lemma contra_of_summand_in_C2
    {B₁ B₂ B₃ C₁ C₂ : Type}
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [AddCommGroup C₁] [AddCommGroup C₂]
    [Module.IsTorsionFree ℤ B₁] [Module.IsTorsionFree ℤ B₂]
    [Module.IsTorsionFree ℤ C₂]
    (hB₁ : Module.rank ℤ B₁ = 1) (hB₂ : Module.rank ℤ B₂ = 1)
    (hC₂ : Module.rank ℤ C₂ = 3) (hIndC₂ : Indecomposable C₂)
    (e : ((B₁ × B₂) × B₃) ≃ₗ[ℤ] (C₁ × C₂))
    {K L : Submodule ℤ (B₁ × B₂)} (hKL : IsCompl K L) (hK_ne : K ≠ ⊥)
    (hK_in : ∀ k ∈ K, (e (k, 0)).1 = 0) : False := by
  -- Map K × {0} and L × B₃ into C₁ × C₂, then intersect with {0} × C₂
  let K' : Submodule ℤ ((B₁ × B₂) × B₃) := K.prod ⊥
  let L' : Submodule ℤ ((B₁ × B₂) × B₃) := L.prod ⊤
  have hKL' : IsCompl K' L' := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, z⟩ ⟨⟨hxK, hz0⟩, ⟨hxL, _⟩⟩
      have hx0 : x = 0 := by
        have : x ∈ K ⊓ L := ⟨hxK, hxL⟩
        rw [hKL.inf_eq_bot] at this
        exact this
      simp only [Submodule.mem_bot] at hz0 ⊢
      exact Prod.ext hx0 hz0
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, z⟩ _
      have hx : x ∈ K ⊔ L := by rw [hKL.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨k, hk, l, hl, rfl⟩
      exact Submodule.mem_sup.mpr ⟨(k, 0), ⟨hk, rfl⟩, (l, z), ⟨hl, trivial⟩, by simp⟩
  let S : Submodule ℤ C₂ := (K'.map e.toLinearMap).comap (LinearMap.inr ℤ C₁ C₂)
  let T : Submodule ℤ C₂ := (L'.map e.toLinearMap).comap (LinearMap.inr ℤ C₁ C₂)
  have hST : IsCompl S T := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro w ⟨hwS, hwT⟩
      change (0, w) ∈ K'.map e.toLinearMap at hwS
      change (0, w) ∈ L'.map e.toLinearMap at hwT
      have h0 : (0, w) ∈ (K' ⊓ L').map e.toLinearMap := by
        rw [Submodule.map_inf e.toLinearMap e.injective]
        exact ⟨hwS, hwT⟩
      rw [hKL'.inf_eq_bot, Submodule.map_bot] at h0
      exact (Prod.mk.inj h0).2
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hmem : (0, w) ∈ (K' ⊔ L').map e.toLinearMap := by
        rw [hKL'.sup_eq_top, Submodule.map_top, LinearEquiv.range]
        trivial
      rw [Submodule.map_sup] at hmem
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
      rcases hu with ⟨⟨k, z⟩, ⟨hk, hz⟩, rfl⟩
      simp only [Submodule.mem_bot] at hz
      subst hz
      have hu1 : (e (k, 0)).1 = 0 := hK_in k hk
      have hv1 : v.1 = 0 := by
        have := congr_arg Prod.fst huv
        simp only [Prod.fst_add, LinearEquiv.coe_coe, hu1, zero_add] at this
        exact this
      have hu_eq : e (k, 0) = (0, (e (k, 0)).2) := Prod.ext hu1 rfl
      have hv_eq : v = (0, v.2) := Prod.ext hv1 rfl
      refine Submodule.mem_sup.mpr ⟨(e (k, 0)).2, ?_, v.2, ?_, ?_⟩
      · change (0, (e (k, 0)).2) ∈ K'.map e.toLinearMap
        rw [← hu_eq]
        exact ⟨(k, 0), ⟨hk, rfl⟩, rfl⟩
      · change (0, v.2) ∈ L'.map e.toLinearMap
        rw [← hv_eq]
        exact hv
      · exact congr_arg Prod.snd huv
  rcases hIndC₂ S T hST with hS_bot | hT_bot
  · -- S = ⊥ contradicts K ≠ ⊥
    have hex : ∃ k ∈ K, k ≠ 0 := by
      by_contra h
      push_neg at h
      exact hK_ne (eq_bot_iff.mpr fun k hk => h k hk)
    obtain ⟨k, hk, hkne⟩ := hex
    have hw : (e (k, 0)).2 ∈ S := by
      change (0, (e (k, 0)).2) ∈ K'.map e.toLinearMap
      have heq : ((0 : C₁), (e (k, 0)).2) = e (k, 0) := Prod.ext (hK_in k hk).symm rfl
      rw [heq]
      exact ⟨(k, 0), ⟨hk, rfl⟩, rfl⟩
    rw [hS_bot] at hw
    have he0 : e (k, 0) = 0 := Prod.ext (hK_in k hk) hw
    have hk0 : (k, (0 : B₃)) = 0 := e.injective (he0.trans (map_zero e).symm)
    exact hkne (Prod.mk.inj hk0).1
  · -- T = ⊥ implies S = ⊤, so rank C₂ = rank S = rank K ≤ rank (B₁ × B₂) ≤ 2 < 3
    have hS_top : S = ⊤ := by
      rw [← hST.sup_eq_top, hT_bot, sup_bot_eq]
    have hS_le : Module.rank ℤ S ≤ Module.rank ℤ (B₁ × B₂) := by
      -- Map S → B₁ × B₂ via w ↦ (e.symm (0, w)).1 is injective
      let φ : S →ₗ[ℤ] B₁ × B₂ :=
        (LinearMap.fst ℤ (B₁ × B₂) B₃).comp
          (e.symm.toLinearMap.comp ((LinearMap.inr ℤ C₁ C₂).comp S.subtype))
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨w, hw⟩ h0
        change (e.symm (0, w)).1 = 0 at h0
        change (0, w) ∈ K'.map e.toLinearMap at hw
        rcases hw with ⟨⟨k, z⟩, ⟨_, hz⟩, heq⟩
        simp only [Submodule.mem_bot] at hz
        subst hz
        have hsymm : e.symm (0, w) = (k, 0) := by
          rw [← heq]; exact e.symm_apply_apply (k, 0)
        rw [hsymm] at h0
        dsimp at h0
        subst h0
        have : ((0 : C₁), w) = 0 := by rw [← heq]; exact map_zero e
        exact Subtype.ext (Prod.mk.inj this).2
      exact LinearMap.rank_le_of_injective φ hφ_inj
    have hrank_S : Module.rank ℤ S = 3 := by
      rw [hS_top, rank_top, hC₂]
    have hrank_prod : Module.rank ℤ (B₁ × B₂) ≤ 2 := rank_prod_le_two hB₁ hB₂
    have h3le2 : (3 : Cardinal) ≤ 2 := by
      calc (3 : Cardinal) = Module.rank ℤ S := hrank_S.symm
        _ ≤ Module.rank ℤ (B₁ × B₂) := hS_le
        _ ≤ 2 := hrank_prod
    norm_num at h3le2

/-! ### Part 3: Splitting `B₁` (or `B₂`) off `C₂` when `q₁ = 0` -/

private lemma contra_of_retract_C2
    {B C₂ : Type} [AddCommGroup B] [AddCommGroup C₂]
    (hB : Module.rank ℤ B = 1) (hC₂ : Module.rank ℤ C₂ = 3)
    (hIndC₂ : Indecomposable C₂)
    (r : B →ₗ[ℤ] C₂) (s : C₂ →ₗ[ℤ] B) (hsr : ∀ x : B, s (r x) = x) : False := by
  have hcomp : IsCompl (LinearMap.range r) (LinearMap.ker s) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro w ⟨⟨x, rfl⟩, hw⟩
      change r x ∈ LinearMap.ker s at hw
      rw [LinearMap.mem_ker, hsr x] at hw
      subst hw; exact map_zero r
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      refine Submodule.mem_sup.mpr ⟨r (s w), ⟨s w, rfl⟩, w - r (s w), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hsr (s w), sub_self]
  rcases hIndC₂ (LinearMap.range r) (LinearMap.ker s) hcomp with hr_bot | hs_bot
  · obtain ⟨x, hx⟩ := exists_ne_zero_of_rank_one hB
    have hrx : r x = 0 := by
      have : r x ∈ LinearMap.range r := ⟨x, rfl⟩
      rwa [hr_bot] at this
    have := hsr x
    rw [hrx, map_zero] at this
    exact hx this.symm
  · have hsinj : Function.Injective s := LinearMap.ker_eq_bot.mp hs_bot
    have hle := LinearMap.rank_le_of_injective s hsinj
    rw [hC₂, hB] at hle
    norm_num at hle

end OMA_mo_253275_Proof

open OMA_mo_253275_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_253275.main := by
  intro B₁ B₂ B₃ C₁ C₂ _ _ _ _ _ _ _ _ _ _ hB₁ hB₂ _ hC₁ hC₂ _ _ _ _ hIndC₂ ⟨e⟩
  let p₁ : B₁ →ₗ[ℤ] C₁ :=
    (LinearMap.fst ℤ C₁ C₂).comp (e.toLinearMap.comp
      ((LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inl ℤ B₁ B₂)))
  let p₂ : B₂ →ₗ[ℤ] C₁ :=
    (LinearMap.fst ℤ C₁ C₂).comp (e.toLinearMap.comp
      ((LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inr ℤ B₁ B₂)))
  let r₁ : B₁ →ₗ[ℤ] C₂ :=
    (LinearMap.snd ℤ C₁ C₂).comp (e.toLinearMap.comp
      ((LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inl ℤ B₁ B₂)))
  let r₂ : B₂ →ₗ[ℤ] C₂ :=
    (LinearMap.snd ℤ C₁ C₂).comp (e.toLinearMap.comp
      ((LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inr ℤ B₁ B₂)))
  let q₁ : C₁ →ₗ[ℤ] B₁ :=
    (LinearMap.fst ℤ B₁ B₂).comp ((LinearMap.fst ℤ (B₁ × B₂) B₃).comp
      (e.symm.toLinearMap.comp (LinearMap.inl ℤ C₁ C₂)))
  let q₂ : C₁ →ₗ[ℤ] B₂ :=
    (LinearMap.snd ℤ B₁ B₂).comp ((LinearMap.fst ℤ (B₁ × B₂) B₃).comp
      (e.symm.toLinearMap.comp (LinearMap.inl ℤ C₁ C₂)))
  let s₁ : C₂ →ₗ[ℤ] B₁ :=
    (LinearMap.fst ℤ B₁ B₂).comp ((LinearMap.fst ℤ (B₁ × B₂) B₃).comp
      (e.symm.toLinearMap.comp (LinearMap.inr ℤ C₁ C₂)))
  let s₂ : C₂ →ₗ[ℤ] B₂ :=
    (LinearMap.snd ℤ B₁ B₂).comp ((LinearMap.fst ℤ (B₁ × B₂) B₃).comp
      (e.symm.toLinearMap.comp (LinearMap.inr ℤ C₁ C₂)))
  -- Matrix identities on B₁ and B₂
  have hid₁ : ∀ x : B₁, q₁ (p₁ x) + s₁ (r₁ x) = x := by
    intro x
    have hsplit : e ((x, 0), 0) = (p₁ x, 0) + (0, r₁ x) := by
      ext <;> simp [p₁, r₁]
    have hsym := congr_arg (fun u => (e.symm u).1.1) hsplit
    rw [e.symm_apply_apply, map_add] at hsym
    simpa [q₁, s₁] using hsym.symm
  have hid₂ : ∀ y : B₂, q₂ (p₂ y) + s₂ (r₂ y) = y := by
    intro y
    have hsplit : e ((0, y), 0) = (p₂ y, 0) + (0, r₂ y) := by
      ext <;> simp [p₂, r₂]
    have hsym := congr_arg (fun u => (e.symm u).1.2) hsplit
    rw [e.symm_apply_apply, map_add] at hsym
    simpa [q₂, s₂] using hsym.symm
  -- Case 1: p₁ = 0
  by_cases hp₁ : p₁ = 0
  · refine contra_of_summand_in_C2 hB₁ hB₂ hC₂ hIndC₂ e
      (K := (⊤ : Submodule ℤ B₁).prod (⊥ : Submodule ℤ B₂))
      (L := (⊥ : Submodule ℤ B₁).prod (⊤ : Submodule ℤ B₂)) ?_ ?_ ?_
    · constructor
      · rw [disjoint_iff, eq_bot_iff]; rintro ⟨x, y⟩ ⟨⟨_, hy⟩, ⟨hx, _⟩⟩; exact Prod.ext hx hy
      · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, y⟩ _
        exact Submodule.mem_sup.mpr ⟨(x, 0), ⟨trivial, rfl⟩, (0, y), ⟨rfl, trivial⟩, by simp⟩
    · obtain ⟨x, hx⟩ := exists_ne_zero_of_rank_one hB₁
      intro hbot
      have hmem : (x, (0 : B₂)) ∈ (⊤ : Submodule ℤ B₁).prod (⊥ : Submodule ℤ B₂) := ⟨trivial, rfl⟩
      rw [hbot] at hmem
      exact hx (Prod.mk.inj hmem).1
    · rintro ⟨x, y⟩ ⟨_, hy⟩
      simp only [Submodule.mem_bot] at hy
      subst hy
      have := congr_arg (fun f : B₁ →ₗ[ℤ] C₁ => f x) hp₁
      simpa [p₁] using this
  -- Case 2: p₂ = 0
  by_cases hp₂ : p₂ = 0
  · refine contra_of_summand_in_C2 hB₁ hB₂ hC₂ hIndC₂ e
      (K := (⊥ : Submodule ℤ B₁).prod (⊤ : Submodule ℤ B₂))
      (L := (⊤ : Submodule ℤ B₁).prod (⊥ : Submodule ℤ B₂)) ?_ ?_ ?_
    · constructor
      · rw [disjoint_iff, eq_bot_iff]; rintro ⟨x, y⟩ ⟨⟨hx, _⟩, ⟨_, hy⟩⟩; exact Prod.ext hx hy
      · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, y⟩ _
        exact Submodule.mem_sup.mpr ⟨(0, y), ⟨rfl, trivial⟩, (x, 0), ⟨trivial, rfl⟩, by simp⟩
    · obtain ⟨y, hy⟩ := exists_ne_zero_of_rank_one hB₂
      intro hbot
      have hmem : ((0 : B₁), y) ∈ (⊥ : Submodule ℤ B₁).prod (⊤ : Submodule ℤ B₂) := ⟨rfl, trivial⟩
      rw [hbot] at hmem
      exact hy (Prod.mk.inj hmem).2
    · rintro ⟨x, y⟩ ⟨hx, _⟩
      simp only [Submodule.mem_bot] at hx
      subst hx
      have := congr_arg (fun f : B₂ →ₗ[ℤ] C₁ => f y) hp₂
      simpa [p₂] using this
  -- Case 3: q₁ = 0
  by_cases hq₁ : q₁ = 0
  · exact contra_of_retract_C2 hB₁ hC₂ hIndC₂ r₁ s₁ fun x => by
      have h := hid₁ x; rw [hq₁] at h; simpa using h
  -- Case 4: q₂ = 0
  by_cases hq₂ : q₂ = 0
  · exact contra_of_retract_C2 hB₂ hC₂ hIndC₂ r₂ s₂ fun y => by
      have h := hid₂ y; rw [hq₂] at h; simpa using h
  -- Case 5: p₁, p₂, q₁, q₂ are all nonzero, hence injective
  have hp₁_inj : Function.Injective p₁ := injective_of_ne_zero_rank_one hB₁ hp₁
  have hp₂_inj : Function.Injective p₂ := injective_of_ne_zero_rank_one hB₂ hp₂
  have hq₁_inj : Function.Injective q₁ := injective_of_ne_zero_rank_one hC₁ hq₁
  have hq₂_inj : Function.Injective q₂ := injective_of_ne_zero_rank_one hC₁ hq₂
  have hpq₁_ne : p₁.comp q₁ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_ne_zero_of_rank_one hC₁
    have := congr_arg (fun f : C₁ →ₗ[ℤ] C₁ => f c) h0
    exact hc (hq₁_inj (hp₁_inj (by simpa using this)))
  have hpq₂_ne : p₂.comp q₂ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_ne_zero_of_rank_one hC₁
    have := congr_arg (fun f : C₁ →ₗ[ℤ] C₁ => f c) h0
    exact hc (hq₂_inj (hp₂_inj (by simpa using this)))
  obtain ⟨a₁, b₁, ha₁, _, hrel₁⟩ := end_rank_one_rat hC₁ hpq₁_ne
  obtain ⟨a₂, b₂, ha₂, _, hrel₂⟩ := end_rank_one_rat hC₁ hpq₂_ne
  -- Let I = range p₁ ⊔ range p₂ ⊆ C₁
  let I : Submodule ℤ C₁ := LinearMap.range p₁ ⊔ LinearMap.range p₂
  have hm_ex : ∃ m : ℕ, 0 < m ∧ ∀ z ∈ I, (m : ℤ) • z ∈ LinearMap.range p₁ := by
    refine ⟨a₁.natAbs, Int.natAbs_pos.mpr ha₁, fun z _ => ?_⟩
    rcases Int.natAbs_eq a₁ with h | h
    · refine ⟨b₁ • q₁ z, ?_⟩
      rw [map_smul]
      change b₁ • (p₁.comp q₁) z = (a₁.natAbs : ℤ) • z
      rw [hrel₁ z, h]
      rfl
    · refine ⟨-(b₁ • q₁ z), ?_⟩
      rw [map_neg, map_smul]
      change -(b₁ • (p₁.comp q₁) z) = (a₁.natAbs : ℤ) • z
      rw [hrel₁ z]
      have : (a₁.natAbs : ℤ) = -a₁ := by linarith
      rw [this, neg_smul]
  have hn_ex : ∃ n : ℕ, 0 < n ∧ ∀ z ∈ I, (n : ℤ) • z ∈ LinearMap.range p₂ := by
    refine ⟨a₂.natAbs, Int.natAbs_pos.mpr ha₂, fun z _ => ?_⟩
    rcases Int.natAbs_eq a₂ with h | h
    · refine ⟨b₂ • q₂ z, ?_⟩
      rw [map_smul]
      change b₂ • (p₂.comp q₂) z = (a₂.natAbs : ℤ) • z
      rw [hrel₂ z, h]
      rfl
    · refine ⟨-(b₂ • q₂ z), ?_⟩
      rw [map_neg, map_smul]
      change -(b₂ • (p₂.comp q₂) z) = (a₂.natAbs : ℤ) • z
      rw [hrel₂ z]
      have : (a₂.natAbs : ℤ) = -a₂ := by linarith
      rw [this, neg_smul]
  classical
  let m : ℕ := Nat.find hm_ex
  let n : ℕ := Nat.find hn_ex
  have hm_spec : 0 < m ∧ ∀ z ∈ I, (m : ℤ) • z ∈ LinearMap.range p₁ := Nat.find_spec hm_ex
  have hn_spec : 0 < n ∧ ∀ z ∈ I, (n : ℤ) • z ∈ LinearMap.range p₂ := Nat.find_spec hn_ex
  -- Prove Nat.gcd m n = 1
  have hgcd : Nat.gcd m n = 1 := by
    by_contra hne
    have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm_spec.1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_left m n)
    have hpn : p ∣ n := hp_dvd.trans (Nat.gcd_dvd_right m n)
    rcases hpm with ⟨m', hm'⟩
    rcases hpn with ⟨n', hn'⟩
    have hm'_pos : 0 < m' := by
      by_contra h0; push_neg at h0
      have : m' = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hm'; exact hm_spec.1.ne' hm'
    have hn'_pos : 0 < n' := by
      by_contra h0; push_neg at h0
      have : n' = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hn'; exact hn_spec.1.ne' hn'
    have hm'_lt : m' < m := by
      rw [hm']; exact lt_mul_of_one_lt_left hm'_pos hp_prime.one_lt
    have hn'_lt : n' < n := by
      rw [hn']; exact lt_mul_of_one_lt_left hn'_pos hp_prime.one_lt
    have hnot_m' : ¬ ∀ z ∈ I, (m' : ℤ) • z ∈ LinearMap.range p₁ := by
      intro h; exact Nat.find_min hm_ex hm'_lt ⟨hm'_pos, h⟩
    have hnot_n' : ¬ ∀ z ∈ I, (n' : ℤ) • z ∈ LinearMap.range p₂ := by
      intro h; exact Nat.find_min hn_ex hn'_lt ⟨hn'_pos, h⟩
    -- Extract y ∈ range p₂ with m' • y ∉ range p₁, and x ∈ range p₁ with n' • x ∉ range p₂
    have hex_y : ∃ y ∈ LinearMap.range p₂, (m' : ℤ) • y ∉ LinearMap.range p₁ := by
      push_neg at hnot_m'
      obtain ⟨z, hzI, hzm'⟩ := hnot_m'
      rcases Submodule.mem_sup.mp hzI with ⟨x, hx, y, hy, rfl⟩
      refine ⟨y, hy, fun hy1 => hzm' ?_⟩
      rw [smul_add]
      exact (LinearMap.range p₁).add_mem ((LinearMap.range p₁).smul_mem _ hx) hy1
    have hex_x : ∃ x ∈ LinearMap.range p₁, (n' : ℤ) • x ∉ LinearMap.range p₂ := by
      push_neg at hnot_n'
      obtain ⟨z, hzI, hzn'⟩ := hnot_n'
      rcases Submodule.mem_sup.mp hzI with ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, hx, fun hx2 => hzn' ?_⟩
      rw [smul_add]
      exact (LinearMap.range p₂).add_mem hx2 ((LinearMap.range p₂).smul_mem _ hy)
    obtain ⟨y, hy2, hym'⟩ := hex_y
    obtain ⟨x, hx1, hxn'⟩ := hex_x
    set u : C₁ := (m' : ℤ) • y
    set v : C₁ := (n' : ℤ) • x
    have hu_ne : u ≠ 0 := fun h0 => hym' (by rw [h0]; exact (LinearMap.range p₁).zero_mem)
    have hv_ne : v ≠ 0 := fun h0 => hxn' (by rw [h0]; exact (LinearMap.range p₂).zero_mem)
    obtain ⟨α, β, hcop, hαβ⟩ := dep_coprime_of_rank_one hC₁ hu_ne hv_ne
    have hpu : (p : ℤ) • u ∈ LinearMap.range p₁ := by
      dsimp [u]
      rw [← mul_smul, ← Nat.cast_mul, ← hm']
      exact hm_spec.2 y (Submodule.mem_sup_right hy2)
    have hpv : (p : ℤ) • v ∈ LinearMap.range p₂ := by
      dsimp [v]
      rw [← mul_smul, ← Nat.cast_mul, ← hn']
      exact hn_spec.2 x (Submodule.mem_sup_left hx1)
    have hu2 : u ∈ LinearMap.range p₂ := (LinearMap.range p₂).smul_mem _ hy2
    have hv1 : v ∈ LinearMap.range p₁ := (LinearMap.range p₁).smul_mem _ hx1
    by_cases hpα : (p : ℤ) ∣ α
    · have hpβ : ¬ ((p : ℤ) ∣ β) := by
        intro hdiv
        have hd : (p : ℤ) ∣ 1 := by
          rcases hcop with ⟨s, t, hst⟩
          rw [← hst]
          exact dvd_add (dvd_mul_of_dvd_right hpα s) (dvd_mul_of_dvd_right hdiv t)
        have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
        exact hp_prime.not_dvd_one hnat
      have hcop_pβ : IsCoprime (p : ℤ) β :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr hpβ
      rcases hcop_pβ with ⟨s, t, hst⟩
      have hv_in : v ∈ LinearMap.range p₂ := by
        have h1 : v = s • ((p : ℤ) • v) + t • (α • u) := by
          rw [hαβ, ← mul_smul s (p : ℤ), ← mul_smul t β, ← add_smul, hst, one_smul]
        rw [h1]
        exact (LinearMap.range p₂).add_mem
          ((LinearMap.range p₂).smul_mem _ hpv)
          ((LinearMap.range p₂).smul_mem _ ((LinearMap.range p₂).smul_mem _ hu2))
      exact hxn' hv_in
    · have hcop_pα : IsCoprime (p : ℤ) α :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr hpα
      rcases hcop_pα with ⟨s, t, hst⟩
      have hu_in : u ∈ LinearMap.range p₁ := by
        have h1 : u = s • ((p : ℤ) • u) + t • (β • v) := by
          rw [← hαβ, ← mul_smul s (p : ℤ), ← mul_smul t α, ← add_smul, hst, one_smul]
        rw [h1]
        exact (LinearMap.range p₁).add_mem
          ((LinearMap.range p₁).smul_mem _ hpu)
          ((LinearMap.range p₁).smul_mem _ ((LinearMap.range p₁).smul_mem _ hv1))
      exact hym' hu_in
  -- Construct section σ : I →ₗ[ℤ] B₁ × B₂ of p = (p₁, p₂)
  let pMap : B₁ × B₂ →ₗ[ℤ] C₁ := p₁.coprod p₂
  have hpMap_range : LinearMap.range pMap = I := by
    ext z
    simp only [LinearMap.mem_range, pMap, LinearMap.coprod_apply, I, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨p₁ x, ⟨x, rfl⟩, p₂ y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨(x, y), rfl⟩
  let uB : ℤ := Nat.gcdA m n
  let vB : ℤ := Nat.gcdB m n
  have hbez : (m : ℤ) * uB + (n : ℤ) * vB = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  have hσ₁_ex : ∀ z : I, ∃ x : B₁, p₁ x = (m : ℤ) • z.1 := fun z => hm_spec.2 z.1 z.2
  have hσ₂_ex : ∀ z : I, ∃ y : B₂, p₂ y = (n : ℤ) • z.1 := fun z => hn_spec.2 z.1 z.2
  let σ₁_fn : I → B₁ := fun z => Classical.choose (hσ₁_ex z)
  let σ₂_fn : I → B₂ := fun z => Classical.choose (hσ₂_ex z)
  have hσ₁ : ∀ z : I, p₁ (σ₁_fn z) = (m : ℤ) • z.1 := fun z => Classical.choose_spec (hσ₁_ex z)
  have hσ₂ : ∀ z : I, p₂ (σ₂_fn z) = (n : ℤ) • z.1 := fun z => Classical.choose_spec (hσ₂_ex z)
  let σ : I →ₗ[ℤ] B₁ × B₂ :=
    { toFun := fun z => (uB • σ₁_fn z, vB • σ₂_fn z)
      map_add' := fun z₁ z₂ => by
        ext
        · apply hp₁_inj
          simp only [Prod.fst_add, map_add, map_smul, hσ₁, Submodule.coe_add, smul_add]
        · apply hp₂_inj
          simp only [Prod.snd_add, map_add, map_smul, hσ₂, Submodule.coe_add, smul_add]
      map_smul' := fun r z => by
        ext
        · apply hp₁_inj
          simp only [RingHom.id_apply, Prod.smul_fst, map_smul, hσ₁, Submodule.coe_smul_of_tower,
            ← mul_smul]
          congr 1; ring
        · apply hp₂_inj
          simp only [RingHom.id_apply, Prod.smul_snd, map_smul, hσ₂, Submodule.coe_smul_of_tower,
            ← mul_smul]
          congr 1; ring }
  have hpσ : ∀ z : I, pMap (σ z) = z.1 := by
    intro z
    simp only [pMap, LinearMap.coprod_apply, σ, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, hσ₁, hσ₂, ← mul_smul]
    rw [mul_comm uB (m : ℤ), mul_comm vB (n : ℤ), ← add_smul, hbez, one_smul]
  -- K = ker pMap and L = range σ are complementary in B₁ × B₂
  let K : Submodule ℤ (B₁ × B₂) := LinearMap.ker pMap
  let L : Submodule ℤ (B₁ × B₂) := LinearMap.range σ
  have hKL : IsCompl K L := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro w ⟨hwK, ⟨z, rfl⟩⟩
      change σ z ∈ LinearMap.ker pMap at hwK
      rw [LinearMap.mem_ker, hpσ z] at hwK
      have hz0 : z = 0 := Subtype.ext hwK
      subst hz0
      exact map_zero σ
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hwI : pMap w ∈ I := by rw [← hpMap_range]; exact ⟨w, rfl⟩
      let z : I := ⟨pMap w, hwI⟩
      refine Submodule.mem_sup.mpr ⟨w - σ z, ?_, σ z, ⟨z, rfl⟩, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hpσ z, sub_self]
  have hK_ne : K ≠ ⊥ := by
    obtain ⟨b₁, hb₁⟩ := exists_ne_zero_of_rank_one hB₁
    obtain ⟨b₂, hb₂⟩ := exists_ne_zero_of_rank_one hB₂
    obtain ⟨r, s, hrs, heq⟩ := dep_of_rank_one hC₁ (p₁ b₁) (p₂ b₂)
    intro hbot
    have hmem : (r • b₁, s • b₂) ∈ K := by
      rw [LinearMap.mem_ker]
      simp only [pMap, LinearMap.coprod_apply, map_smul]
      exact heq
    rw [hbot, Submodule.mem_bot] at hmem
    rcases hrs with hr | hs
    · exact hr ((smul_eq_zero.mp (Prod.mk.inj hmem).1).resolve_right hb₁)
    · exact hs ((smul_eq_zero.mp (Prod.mk.inj hmem).2).resolve_right hb₂)
  have hK_in : ∀ k ∈ K, (e (k, 0)).1 = 0 := by
    rintro ⟨x, y⟩ hk
    rw [LinearMap.mem_ker] at hk
    have hdecomp : ((x, y), (0 : B₃)) = ((x, 0), 0) + ((0, y), 0) := by simp
    rw [hdecomp, map_add, Prod.fst_add]
    exact hk
  exact contra_of_summand_in_C2 hB₁ hB₂ hC₂ hIndC₂ e hKL hK_ne hK_in
