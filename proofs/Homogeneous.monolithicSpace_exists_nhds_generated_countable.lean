import FormalConjectures.Paper.Homogenous
import Mathlib

/-!
Disproof of `Homogeneous.monolithicSpace_exists_nhds_generated_countable` via an inverse
limit of one-point compactifications of discrete spaces of padded sequences in `ω₁`.
-/

open TopologicalSpace Topology Filter Set
open scoped Cardinal OnePoint

namespace Arh

abbrev W : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_W : #W = ℵ₁ := Cardinal.mk_ord_toType _

instance : Uncountable W := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_W]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_Iic (a : W) : (Iic a).Countable := by
  have h : #(Iio a) < Order.succ ℵ₀ :=
    (Cardinal.mk_Iio_lt a (by simp)).trans_eq (mk_W.trans Cardinal.succ_aleph0.symm)
  have h2 := Cardinal.le_aleph0_iff_set_countable.mp (Order.lt_succ_iff.mp h)
  rw [show Iic a = insert a (Iio a) by ext x; simp [le_iff_eq_or_lt]]
  exact h2.insert a

theorem exists_gt_of_countable {S : Set W} (hS : S.Countable) : ∃ x, ∀ a ∈ S, a < x := by
  have hc : (⋃ a ∈ S, Iic a).Countable := hS.biUnion fun a _ => countable_Iic a
  have hne : (⋃ a ∈ S, Iic a) ≠ univ := fun h => not_countable_univ (h ▸ hc)
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
  exact ⟨x, fun a ha => by_contra fun h => hx (mem_biUnion ha (not_lt.mp h))⟩

def S : Type := W → W

instance : TopologicalSpace S := ⊥
instance : DiscreteTopology S := ⟨rfl⟩

abbrev A : Type := OnePoint S

noncomputable def w0 : W := Classical.arbitrary W

open Classical in
noncomputable def res (α : W) (t : S) : S := fun γ => if γ ≤ α then t γ else w0

def Xset : Set (W → A) :=
  {f | ∀ (α β : W), α ≤ β → ∀ (t : S), f β = ↑t → f α = ↑(res α t)}

theorem isOpen_eq_coe (t : S) : IsOpen {x : A | x = ↑t} := by
  rw [show {x : A | x = ↑t} = ((↑) '' ({t} : Set S)) by ext; simp]
  exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)

theorem isOpen_eval (α : W) {P : A → Prop} (hP : IsOpen {x : A | P x}) :
    IsOpen {f : W → A | P (f α)} :=
  hP.preimage (continuous_apply α : Continuous fun f : W → A => f α)

theorem isClosed_Xset : IsClosed Xset := by
  rw [← isOpen_compl_iff, show Xsetᶜ = ⋃ (α : W) (β : W) (_ : α ≤ β) (t : S),
      {f : W → A | f β = ↑t} ∩ {f : W → A | f α ≠ ↑(res α t)} by ext f; simp [Xset]]
  exact isOpen_iUnion fun α => isOpen_iUnion fun β => isOpen_iUnion fun _ => isOpen_iUnion fun t =>
    (isOpen_eval β (isOpen_eq_coe t)).inter (isOpen_eval α isOpen_compl_singleton)

abbrev X : Type := Xset

instance : CompactSpace X := isCompact_iff_compactSpace.mp isClosed_Xset.isCompact

instance : Nonempty X := ⟨⟨fun _ => ∞, fun _ _ _ _ h => absurd h (OnePoint.infty_ne_coe _)⟩⟩

theorem not_countablyGenerated (f : X) : ¬(𝓝 f).IsCountablyGenerated := by
  classical
  intro hcg
  obtain ⟨U, hU⟩ := (𝓝 f).exists_antitone_basis
  have key : ∀ n, ∃ I : Finset W, ∃ u : W → Set A,
      (∀ α ∈ I, IsOpen (u α) ∧ f.1 α ∈ u α) ∧ ∀ g : X, (∀ α ∈ I, g.1 α ∈ u α) → g ∈ U n := by
    intro n
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).mp (hU.toHasBasis.mem_of_mem trivial)
    obtain ⟨O, hOV, hO, hCO⟩ := mem_nhds_iff.mp hV
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hO f.1 hCO
    exact ⟨I, u, hu, fun g hg => hVU (hOV (hIu hg))⟩
  choose I u hu_spec hU_spec using key
  have finish (g : W → A) (hg : g ∈ Xset) (hne : g ≠ f.1)
      (hm : ∀ n, ∀ α ∈ I n, g α ∈ u n α) : False := by
    obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp
      (isOpen_compl_singleton.mem_nhds fun (e : f = ⟨g, hg⟩) => hne (congrArg Subtype.val e).symm)
    exact hn (hU_spec n ⟨g, hg⟩ (hm n)) rfl
  by_cases hfull : ∀ α, f.1 α ≠ ∞
  · obtain ⟨γ, hγ⟩ := exists_gt_of_countable (countable_iUnion fun n => (I n).countable_toSet)
    let g : W → A := fun α => if α ≤ γ then f.1 α else ∞
    refine finish g (fun α β h t ht => ?_) (fun he => ?_) (fun n α hα => ?_)
    · dsimp only [g] at ht ⊢
      split_ifs at ht with hβ
      · rw [if_pos (h.trans hβ)]; exact f.2 α β h t ht
      · exact absurd ht (OnePoint.infty_ne_coe _)
    · obtain ⟨γ', hγ'⟩ := exists_gt_of_countable (countable_singleton γ)
      have h1 : g γ' = ∞ := if_neg (not_le.2 (hγ' γ rfl))
      exact hfull γ' (he ▸ h1)
    · dsimp only [g]
      rw [if_pos (hγ α (mem_iUnion.2 ⟨n, hα⟩)).le]
      exact (hu_spec n α hα).2
  · push Not at hfull
    obtain ⟨lam, hlam, hmin⟩ := wellFounded_lt.has_min {α : W | f.1 α = ∞} hfull
    have hex (β : W) (hβ : β < lam) : ∃ t : S, f.1 β = ↑t := by
      cases he : f.1 β with
      | none => exact absurd he (hmin β · hβ)
      | some s => exact ⟨s, rfl⟩
    choose t ht using hex
    let ext (ξ : W) : S := fun γ => if h : γ < lam then t γ h γ else if γ = lam then ξ else w0
    have hext_inj : Function.Injective ext := fun _ _ h => by
      have := congrFun h lam; simpa [ext] using this
    have avoids : ∀ n, ∃ K : Set S, K.Countable ∧
        (lam ∈ I n → ∀ x : S, x ∉ K → (↑x : A) ∈ u n lam) := fun n => by
      by_cases hl : lam ∈ I n
      · obtain ⟨s, ⟨_, hsC⟩, hsU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp
          ((hu_spec n lam hl).1.mem_nhds (hlam ▸ (hu_spec n lam hl).2))
        exact ⟨s, hsC.finite_of_discrete.countable, fun _ x hx => hsU (Or.inl ⟨x, hx, rfl⟩)⟩
      · exact ⟨∅, countable_empty, fun h => absurd h hl⟩
    choose K hKc hKu using avoids
    have hpre : (ext ⁻¹' ⋃ n, K n) ≠ univ := fun h =>
      not_countable_univ (h ▸ (countable_iUnion hKc).preimage_of_injOn hext_inj.injOn)
    obtain ⟨ξ, hξ⟩ := (ne_univ_iff_exists_notMem _).mp hpre
    let g : W → A := fun α => if α = lam then ↑(ext ξ) else f.1 α
    refine finish g (fun α β h s hs => ?_) (fun he => ?_) (fun n α hα => ?_)
    · dsimp only [g] at hs ⊢
      by_cases hβ : β = lam
      · rw [if_pos hβ] at hs
        obtain rfl := OnePoint.coe_injective hs
        rcases (hβ ▸ h).eq_or_lt with hα | hlt
        · rw [if_pos hα, hα]
          congr 1; funext γ
          by_cases h1 : γ < lam
          · simp [res, ext, h1, h1.le]
          · by_cases h2 : γ = lam
            · subst h2; simp [res, ext]
            · have h3 : ¬γ ≤ lam := fun hl => h2 (le_antisymm hl (not_lt.1 h1))
              simp [res, ext, h1, h2, h3]
        · rw [if_neg hlt.ne, ht α hlt]
          congr 1; funext γ
          by_cases hγ : γ ≤ α
          · have hγl : γ < lam := hγ.trans_lt hlt
            have h0 := OnePoint.coe_injective ((f.2 γ α hγ (t α hlt) (ht α hlt)).symm.trans (ht γ hγl))
            simpa [res, ext, hγ, hγl] using congrFun h0 γ
          · have h0 := OnePoint.coe_injective ((ht α hlt).symm.trans (f.2 α α le_rfl (t α hlt) (ht α hlt)))
            simpa [res, hγ] using congrFun h0 γ
      · rw [if_neg hβ] at hs
        have hα : α ≠ lam := fun e => OnePoint.infty_ne_coe _ (hlam ▸ f.2 lam β (e ▸ h) s hs)
        rw [if_neg hα]
        exact f.2 α β h s hs
    · have := congrFun he lam
      dsimp only [g] at this
      rw [if_pos rfl, hlam] at this
      exact OnePoint.coe_ne_infty _ this
    · dsimp only [g]
      split_ifs with hαl
      · subst hαl; exact hKu n hα (ext ξ) fun hm => hξ (mem_iUnion.2 ⟨n, hm⟩)
      · exact (hu_spec n α hα).2

theorem networkWeight_cube_le (N : Type) : networkWeight (N → Bool) ≤ #N + ℵ₀ := by
  classical
  let B : List N × List N → Set (N → Bool) := fun p =>
    {g | (∀ n ∈ p.1, g n = true) ∧ ∀ n ∈ p.2, g n = false}
  have hB : IsNetwork (range B) := by
    intro U hU x hx
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU x hx
    refine ⟨B ((I.filter fun n => x n = true).toList, (I.filter fun n => x n = false).toList),
      mem_range_self _, by simp [B], fun g hg => hIu fun n hn => ?_⟩
    have : g n = x n := by
      cases hx : x n
      · exact hg.2 n (by simpa [hx] using hn)
      · exact hg.1 n (by simpa [hx] using hn)
    exact this ▸ (hu n hn).2
  have h2 : #(List N × List N) ≤ #N + ℵ₀ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id]
    have h3 := Cardinal.mk_list_le_max N
    calc #(List N) * #(List N) ≤ max ℵ₀ #N * max ℵ₀ #N := mul_le_mul' h3 h3
      _ = max ℵ₀ #N := Cardinal.mul_eq_self (le_max_left _ _)
      _ ≤ #N + ℵ₀ := max_le le_add_self le_self_add
  calc networkWeight (N → Bool) ≤ #(range B) + ℵ₀ := hB.networkWeight_le
    _ ≤ (#N + ℵ₀) + ℵ₀ := by gcongr; exact Cardinal.mk_range_le.trans h2
    _ = #N + ℵ₀ := by rw [add_assoc, Cardinal.aleph0_add_aleph0]

open Classical in
theorem nw_closure_le_of_sep (s : Set X) (N : Set (W × S))
    (hinj : ∀ E ∈ closure s, ∀ E' ∈ closure s,
      (∀ p ∈ N, (E.1 p.1 = ↑p.2 ↔ E'.1 p.1 = ↑p.2)) → E = E') :
    networkWeight (closure s) ≤ #N + ℵ₀ := by
  have : CompactSpace (closure s) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let r : closure s → (N → Bool) := fun E p => decide (E.1.1 p.1.1 = ↑p.1.2)
  have hr : Continuous r := continuous_pi fun p => by
    have hc : Continuous fun E : closure s => E.1.1 p.1.1 :=
      (continuous_apply p.1.1).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hd : Continuous fun x : A => decide (x = ↑p.1.2) := continuous_def.2 fun U _ => by
      have : ((fun x : A => decide (x = ↑p.1.2)) ⁻¹' U) =
          (if true ∈ U then {x : A | x = ↑p.1.2} else ∅) ∪
          (if false ∈ U then {x : A | x ≠ ↑p.1.2} else ∅) := by
        ext x; by_cases hx : x = ↑p.1.2 <;> simp [hx]
      rw [this]
      refine IsOpen.union ?_ ?_ <;> split_ifs
      exacts [isOpen_eq_coe _, isOpen_empty, isOpen_compl_singleton, isOpen_empty]
    exact hd.comp hc
  have hri : Function.Injective r := fun E E' h =>
    Subtype.ext (hinj E.1 E.2 E'.1 E'.2 fun p hp => by simpa [r] using congrFun h ⟨p, hp⟩)
  exact (hr.isClosedEmbedding hri).isInducing.networkWeight_le.trans (networkWeight_cube_le N)

theorem isOpen_Xeval (α : W) {P : A → Prop} (hP : IsOpen {x : A | P x}) :
    IsOpen {f : X | P (f.1 α)} :=
  (isOpen_eval α hP).preimage continuous_subtype_val

theorem mem_of_closure {s : Set X} {E : X} (hE : E ∈ closure s) {α : W} {t : S}
    (h : E.1 α = ↑t) : ∃ f ∈ s, f.1 α = ↑t := by
  obtain ⟨f, hfU, hfs⟩ := mem_closure_iff.mp hE _ (isOpen_Xeval α (isOpen_eq_coe t)) h
  exact ⟨f, hfs, hfU⟩

theorem agree_of_mem {s : Set X} {E E' : X} (hE : E ∈ closure s) (hE' : E' ∈ closure s) {α : W}
    (h : ∀ t : S, (∃ f ∈ s, f.1 α = ↑t) → (E.1 α = ↑t ↔ E'.1 α = ↑t)) : E.1 α = E'.1 α := by
  cases h1 : E.1 α with
  | none =>
    cases h2 : E'.1 α with
    | none => rfl
    | some t =>
      obtain ⟨f, hf, hft⟩ := mem_of_closure hE' h2
      exact absurd (((h t ⟨f, hf, hft⟩).mpr h2).symm.trans h1) (OnePoint.coe_ne_infty _)
  | some t =>
    obtain ⟨f, hf, hft⟩ := mem_of_closure hE h1
    exact ((h t ⟨f, hf, hft⟩).mp h1).symm

theorem nw_uncountable (s : Set X) (hs : ¬s.Countable) :
    networkWeight (closure s) ≤ #s + ℵ₀ := by
  classical
  let N : Set (W × S) := {p | ∃ f ∈ s, f.1 p.1 = ↑p.2}
  have h1 := nw_closure_le_of_sep s N fun E hE E' hE' h =>
    Subtype.ext <| funext fun α => agree_of_mem hE hE' fun t ht => h (α, t) ht
  let φ : N → s × W := fun p => (⟨p.2.choose, p.2.choose_spec.1⟩, p.1.1)
  have hφ : Function.Injective φ := fun ⟨⟨α, t⟩, hp⟩ ⟨⟨β, t'⟩, hq⟩ he => by
    have hf : hp.choose = hq.choose := congrArg (·.1.1) he
    have hα : α = β := congrArg Prod.snd he
    subst hα
    obtain rfl := OnePoint.coe_injective (hp.choose_spec.2.symm.trans (hf ▸ hq.choose_spec.2))
    rfl
  have hs' : ℵ₁ ≤ #s := by
    rw [← Cardinal.succ_aleph0, Order.succ_le_iff, Cardinal.aleph0_lt_mk_iff]
    exact not_countable_iff.mp (mt countable_coe_iff.mp hs)
  have h2 : #N ≤ #s := calc #N ≤ #(s × W) := Cardinal.mk_le_of_injective hφ
    _ = #s * ℵ₁ := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_W]
    _ = #s := Cardinal.mul_eq_left ((Cardinal.aleph0_le_aleph 1).trans hs') hs'
        (Cardinal.aleph_pos 1).ne'
  exact h1.trans (by gcongr)

theorem nw_countable (s : Set X) (hs : s.Countable) :
    networkWeight (closure s) ≤ #s + ℵ₀ := by
  classical
  let d : X → X → W := fun f g => if h : ∃ α, f.1 α ≠ g.1 α then h.choose else w0
  obtain ⟨β, hβ⟩ := exists_gt_of_countable ((hs.prod hs).image fun p : X × X => d p.1 p.2)
  have hd : ∀ f ∈ s, ∀ g ∈ s, f ≠ g → ∃ α ≤ β, f.1 α ≠ g.1 α := fun f hf g hg hne => by
    have h : ∃ α, f.1 α ≠ g.1 α := by_contra fun h' => hne (Subtype.ext (funext (by simpa using h')))
    have := hβ (d f g) ⟨(f, g), ⟨hf, hg⟩, rfl⟩
    simp only [d, dif_pos h] at this
    exact ⟨h.choose, this.le, h.choose_spec⟩
  let N : Set (W × S) := {p | p.1 ≤ β ∧ ∃ f ∈ s, f.1 p.1 = ↑p.2}
  let φ : N → s × Iic β := fun p => (⟨p.2.2.choose, p.2.2.choose_spec.1⟩, ⟨p.1.1, p.2.1⟩)
  have hφ : Function.Injective φ := fun ⟨⟨α, t⟩, hp⟩ ⟨⟨γ, t'⟩, hq⟩ he => by
    have hf : hp.2.choose = hq.2.choose := congrArg (·.1.1) he
    have hα : α = γ := congrArg (fun z => z.2.1) he
    subst hα
    obtain rfl := OnePoint.coe_injective (hp.2.choose_spec.2.symm.trans (hf ▸ hq.2.choose_spec.2))
    rfl
  have := hs.to_subtype
  have := (countable_Iic β).to_subtype
  have : Countable N := hφ.countable
  have step (E₁ E₂ : X) (hE₁ : E₁ ∈ closure s) (hE₂ : E₂ ∈ closure s)
      (hag : ∀ α ≤ β, E₁.1 α = E₂.1 α) (α : W) (t : S) (h1 : E₁.1 α = ↑t) : E₂.1 α = ↑t := by
    by_cases hα : α ≤ β
    · exact (hag α hα).symm.trans h1
    · have hle : β ≤ α := (not_le.1 hα).le
      have hβ1 : E₁.1 β = ↑(res β t) := E₁.2 β α hle t h1
      have hβ2 : E₂.1 β = ↑(res β t) := (hag β le_rfl).symm.trans hβ1
      by_contra h2
      have exPair {E : X} (hE : E ∈ closure s) {P : A → Prop} (hoP : IsOpen {x : A | P x})
          (ha : E.1 β = ↑(res β t)) (hb : P (E.1 α)) : ∃ f ∈ s, f.1 β = ↑(res β t) ∧ P (f.1 α) := by
        have ho : IsOpen {f : X | f.1 β = ↑(res β t) ∧ P (f.1 α)} :=
          (isOpen_Xeval β (isOpen_eq_coe _)).inter (isOpen_Xeval α hoP)
        obtain ⟨f, hfU, hfs⟩ := mem_closure_iff.mp hE _ ho ⟨ha, hb⟩
        exact ⟨f, hfs, hfU⟩
      obtain ⟨f₁, hf₁, hf₁β, hf₁α⟩ := exPair hE₁ (isOpen_eq_coe t) hβ1 h1
      obtain ⟨f₂, hf₂, hf₂β, hf₂α⟩ := exPair hE₂ isOpen_compl_singleton hβ2 h2
      obtain ⟨γ, hγ, hdiff⟩ := hd f₁ hf₁ f₂ hf₂ fun e => hf₂α (e ▸ hf₁α)
      exact hdiff ((f₁.2 γ β hγ _ hf₁β).trans (f₂.2 γ β hγ _ hf₂β).symm)
  have h1 := nw_closure_le_of_sep s N fun E hE E' hE' h => by
    have hag : ∀ α ≤ β, E.1 α = E'.1 α :=
      fun α hα => agree_of_mem hE hE' fun t ht => h (α, t) ⟨hα, ht⟩
    refine Subtype.ext <| funext fun α => ?_
    cases hEc : E.1 α with
    | none =>
      cases hE'c : E'.1 α with
      | none => rfl
      | some t =>
        have h2 := step E' E hE' hE (fun γ hγ => (hag γ hγ).symm) α t hE'c
        exact hEc.symm.trans h2
    | some t => exact (step E E' hE hE' hag α t hEc).symm
  calc networkWeight (closure s) ≤ #N + ℵ₀ := h1
    _ ≤ ℵ₀ + ℵ₀ := by gcongr; exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    _ = ℵ₀ := Cardinal.aleph0_add_aleph0
    _ ≤ #s + ℵ₀ := le_add_self

instance : Homogeneous.MonolithicSpace X := by
  rw [Homogeneous.monolithicSpace_iff_networkWeight_closure_le]
  intro s
  by_cases hs : s.Countable
  · exact nw_countable s hs
  · exact nw_uncountable s hs

end Arh

theorem OMA.disproof : ¬ (type_of% @Homogeneous.monolithicSpace_exists_nhds_generated_countable) := by
  intro h
  obtain ⟨x, hx⟩ := h Arh.X inferInstance inferInstance inferInstance inferInstance inferInstance
  exact Arh.not_countablyGenerated x hx
