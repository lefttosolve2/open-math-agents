import OMAStatements.S_arxiv_2309_16252

-- Credit: @ordinarybob

/-! Regular wreath products give finite perfect covers with prescribed socle.
The base is the unique minimal normal subgroup, and one extra base generator suffices for any nontrivial
perfect top group. Centerless top groups need no extra generators at ranks at least two. -/
open Set Function RegularWreathProduct
open scoped commutatorElement
-- The following central-lifting theorem is reused from the project's checked
-- reductions/arxiv-2309.16252.R1.H1.R1.lean (NikolovLift.lift_perfect).
namespace NikolovLift
open Function
open scoped commutatorElement
/-- The image of a commutator subgroup under an epimorphism. -/
private theorem derived_image {F G : Type} [Group F] [Group G] (f : F →* G) (hf : Surjective f) :
    (commutator F).map f = commutator G := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]

private theorem descend {I A : Type} [Group A] (w : I → FreeGroup I) (e : FreeGroup I →* A)
    (he : ∀ i, e (FreeGroup.of i) = e (w i)) :
    ∃ g : PresentedGroup (Set.range fun i => FreeGroup.of i * (w i)⁻¹) →* A,
      ∀ u, g (PresentedGroup.mk _ u) = e u := by
  let R := Set.range fun i => FreeGroup.of i * (w i)⁻¹
  have ker : Subgroup.normalClosure R ≤ e.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    simp [MonoidHom.mem_ker,he]
  exact ⟨QuotientGroup.lift _ e (fun x hx => MonoidHom.mem_ker.mp (ker hx)), fun _ => rfl⟩

/-- An image surjecting modulo a central kernel contains the whole derived
subgroup. In a perfect total group the lifted homomorphism is surjective. -/
private theorem central_surj {P A B : Type} [Group P] [Group A] [Group B]
    (g : P →* A) (q : A →* B) (hc : q.ker ≤ Subgroup.center A)
    (hs : Surjective (q.comp g)) (perf : commutator A = ⊤) : Surjective g := by
  have decomp (a : A) : ∃ p : P, ∃ z : Subgroup.center A, a = g p * z.val := by
    obtain ⟨p,hp⟩ := hs (q a)
    change q (g p) = q a at hp
    refine ⟨p,⟨(g p)⁻¹*a, hc ?_⟩, by simp⟩
    simp [MonoidHom.mem_ker,hp]
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← perf, commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a,b,rfl⟩
  obtain ⟨x,z,rfl⟩ := decomp a
  obtain ⟨y,t,rfl⟩ := decomp b
  refine ⟨⁅x,y⁆, ?_⟩
  rw [map_commutatorElement,commutatorElement_mul_left_eq_conj_mul,
    (show Commute z.val (g y * t.val) from (Subgroup.mem_center_iff.mp z.property _).symm).commutator_eq]
  rw [commutatorElement_mul_right_eq_mul_conj,
    (show Commute (g x) t.val from Subgroup.mem_center_iff.mp t.property _).commutator_eq]
  simp

/-- A fixed finite perfect presentation lifts all epimorphisms from the
original group through arbitrary central extensions with perfect total group. -/
theorem lift_perfect (Γ : Type) [Group Γ] (fg : Group.FG Γ) (perf : commutator Γ = ⊤) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ p : P →* Γ, Surjective p ∧
        ∀ (A B : Type) [Group A] [Group B] (q : A →* B) (f : Γ →* B),
          Surjective q → q.ker ≤ Subgroup.center A → commutator A = ⊤ → Surjective f →
          ∃ g : P →* A, Surjective g ∧ q.comp g = f.comp p := by
  classical
  obtain ⟨I,finite,π,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp fg
  let : Finite I := finite
  have full : (commutator (FreeGroup I)).map π = ⊤ := (derived_image π onto).trans perf
  have words (i : I) : ∃ w ∈ commutator (FreeGroup I), π w = π (FreeGroup.of i) := by
    exact (show π (FreeGroup.of i) ∈ (commutator (FreeGroup I)).map π by rw [full]; trivial)
  choose w hw hwπ using words
  let R := Set.range fun i => FreeGroup.of i * (w i)⁻¹
  let m := PresentedGroup.mk R
  have hm : Surjective m := PresentedGroup.mk_surjective R
  have mw (i : I) : m (FreeGroup.of i) = m (w i) :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i,rfl⟩
  have perfect : commutator (PresentedGroup R) = ⊤ := by
    apply top_unique
    rw [← MonoidHom.range_eq_top.mpr hm, MonoidHom.range_eq_map, ← FreeGroup.closure_range_of I, MonoidHom.map_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [mw, ← derived_image m hm]
    exact ⟨w i, hw i, rfl⟩
  obtain ⟨p,hp⟩ := descend w π (fun i => (hwπ i).symm)
  have pon : Surjective p := fun a => by obtain ⟨u,hu⟩ := onto a; exact ⟨m u,(hp u).trans hu⟩
  refine ⟨PresentedGroup R,inferInstance,Group.fg_of_surjective hm,perfect,p,pon,?_⟩
  intro A B _ _ q f hq hc hA hf
  choose a ha using fun i : I => hq (f (π (FreeGroup.of i)))
  let e := FreeGroup.lift a
  have qe : q.comp e = f.comp π := FreeGroup.ext_hom _ _ (fun i => by simpa [e] using ha i)
  have eqe (u) : q (e u) = f (π u) := DFunLike.congr_fun qe u
  -- Each generator lift differs from the lift of its chosen word by a central element.
  let δ (i : I) : Subgroup.center A :=
    ⟨(e (FreeGroup.of i))⁻¹ * e (w i), hc (by simp [MonoidHom.mem_ker,eqe,hwπ])⟩
  let z := FreeGroup.lift δ
  let adjusted : FreeGroup I →* A :=
    { toFun := fun u => e u * (z u).val
      map_one' := by simp
      map_mul' := by
        intro u v
        simp only [map_mul, Subgroup.coe_mul]
        calc
          e u * e v * ((z u).val * (z v).val) = e u * (e v * (z u).val) * (z v).val := by group
          _ = e u * ((z u).val * e v) * (z v).val := by rw [Subgroup.mem_center_iff.mp (z u).property (e v)]
          _ = _ := by group }
  have fixed (i : I) : adjusted (FreeGroup.of i) = e (w i) := by
    change e (FreeGroup.of i) * (z (FreeGroup.of i)).val = _
    simp [z,δ]
  -- The correction is an abelian-valued homomorphism, hence trivial on commutator words.
  have keep (i : I) : adjusted (w i) = e (w i) := by
    have kill : commutator (FreeGroup I) ≤ z.ker := by
      rw [commutator_eq_closure,Subgroup.closure_le]
      rintro _ ⟨u,v,rfl⟩
      change z ⁅u,v⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact Subtype.ext (Subgroup.mem_center_iff.mp (z v).property (z u).val)
    have h := MonoidHom.mem_ker.mp (kill (hw i))
    change e (w i) * (z (w i)).val = _
    simp [h]
  obtain ⟨g,hg⟩ := descend w adjusted (fun i => (fixed i).trans (keep i).symm)
  have square : q.comp g = f.comp p := by
    have eq : (q.comp g).comp m = (f.comp p).comp m := by
      apply FreeGroup.ext_hom
      intro i
      change q (g (m (FreeGroup.of i))) = f (p (m (FreeGroup.of i)))
      rw [hg,fixed,eqe,hwπ,hp]
    apply MonoidHom.ext
    intro x
    obtain ⟨u,rfl⟩ := hm x
    exact DFunLike.congr_fun eq u
  exact ⟨g,central_surj g q hc (square ▸ hf.comp pon) hA,square⟩
end NikolovLift

namespace OMA.R_arxiv_2309_16252_R3
private abbrev A5 := alternatingGroup (Fin 5)

private def baseHom {D Q : Type} [Group D] [Group Q] : (Q → D) →* D ≀ᵣ Q where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

private noncomputable def lamp {D Q : Type} [Group D] [Group Q] (i : Q) : D →* D ≀ᵣ Q := by
  classical
  exact baseHom.comp (MonoidHom.mulSingle (fun _ : Q => D) i)

private theorem lamp_conjugate {D Q : Type} [Group D] [Group Q] (i : Q) (a : D) :
    (inl i : D ≀ᵣ Q) * lamp (1:Q) a * (inl i)⁻¹ = lamp i a := by
  classical
  ext j
  · by_cases h : i = j
    · subst j; simp [lamp,baseHom]
    · have hn : i⁻¹*j ≠ 1 := by intro hh; exact h (inv_mul_eq_one.mp hh)
      simp [lamp,baseHom,Pi.mulSingle_apply,Ne.symm h,hn]
  · simp [lamp,baseHom]

private theorem wreath_span {D Q : Type} [Group D] [Group Q] [Finite Q]
    (K : Subgroup (D ≀ᵣ Q)) (hQ : ∀ q : Q, inl q ∈ K) (hD : ∀ a : D, lamp (1:Q) a ∈ K) : K = ⊤ := by
  classical
  have hi (i : Q) (a : D) : lamp i a ∈ K := by
    rw [←lamp_conjugate]
    exact K.mul_mem (K.mul_mem (hQ i) (hD a)) (K.inv_mem (hQ i))
  apply top_unique
  intro w _
  have hb : w.left ∈ K.comap baseHom := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    exact hi i (w.left i)
  have hg := K.mul_mem (show baseHom w.left ∈ K from hb) (hQ w.right)
  have he : baseHom w.left * inl w.right = w := by ext <;> simp [baseHom]
  simpa only [he] using hg

private theorem image_perfect {G W : Type} [Group G] [Group W] (hp : commutator G = ⊤)
    (f : G →* W) (g : G) : f g ∈ commutator W := by
  have hle : (commutator G).map f ≤ commutator W := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  exact hle ⟨g,by simp [hp],rfl⟩

private theorem wreath_perfect {D Q : Type} [Group D] [Group Q] [Finite Q]
    (hD : commutator D = ⊤) (hQ : commutator Q = ⊤) : commutator (D ≀ᵣ Q) = ⊤ :=
  wreath_span _ (image_perfect hQ inl) (image_perfect hD (lamp (1:Q)))

private theorem wreath_rank {D Q : Type} [Group D] [Group Q] [Finite Q] (s : Finset Q) (t : Finset D)
    (hs : Subgroup.closure (s:Set Q) = ⊤) (ht : Subgroup.closure (t:Set D) = ⊤) :
    ∃ u : Finset (D ≀ᵣ Q), u.card ≤ s.card+t.card ∧ Subgroup.closure (u:Set (D ≀ᵣ Q)) = ⊤ := by
  classical
  let u := s.image (inl : Q →* D ≀ᵣ Q) ∪ t.image (lamp (1:Q))
  let K := Subgroup.closure (u : Set (D ≀ᵣ Q))
  refine ⟨u,(Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le),?_⟩
  have step {G : Type} [Group G] (f : G →* D ≀ᵣ Q) (v : Finset G)
      (hv : Subgroup.closure (v:Set G) = ⊤) (hf : ∀ g ∈ v, f g ∈ K) : ∀ g, f g ∈ K := by
    have hle : Subgroup.closure (v:Set G) ≤ K.comap f := (Subgroup.closure_le _).mpr hf
    rw [hv] at hle
    exact fun g => hle (Subgroup.mem_top g)
  apply wreath_span K
  · apply step (inl : Q →* D ≀ᵣ Q) s hs
    intro q hq; exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
  · apply step (lamp (1:Q)) t ht
    intro a ha; exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

/-- The finite groups considered in the uniform-source step have no nontrivial abelian normal subgroup. -/
private def radicalFree (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → (∀ x y : N, x*y = y*x) → N = ⊥

private theorem simple_perfect_radicalFree {D : Type} [Group D] [IsSimpleGroup D]
    (hp : commutator D = ⊤) : radicalFree D := by
  intro N hn hc
  rcases hn.eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    have comm (x y : D) : x*y = y*x := by
      have hxy := hc ⟨x,by simp [h]⟩ ⟨y,by simp [h]⟩
      exact congrArg Subtype.val hxy
    have hbot := (commutator_eq_bot_iff D).mpr ⟨⟨comm⟩⟩
    exact top_ne_bot (hp.symm.trans hbot)

private theorem trivial_of_disjoint_base {D Q : Type} [Group D] [Group Q] [Nontrivial D]
    {N : Subgroup (D ≀ᵣ Q)} (hnormal : N.Normal)
    (clear : ∀ f : Q → D, baseHom f ∈ N → f = 1) : N = ⊥ := by
  classical
  have trivial {w : D ≀ᵣ Q} (hw : w ∈ N) (hw1 : w.right = 1) : w = 1 := by
    have he : baseHom w.left = w := by cases w; simp_all [baseHom]
    have hf : baseHom w.left ∈ N := by rwa [he]
    rw [←he,clear _ hf,map_one]
  apply eq_bot_iff.mpr
  intro w hw
  change w = 1
  apply trivial hw
  by_contra hne
  obtain ⟨a,ha⟩ := exists_ne (1:D)
  let b : D ≀ᵣ Q := lamp (1:Q) a
  have hb1 : b.right = 1 := rfl
  have hcomm : ⁅w,b⁆ ∈ N := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, ←mul_assoc b w⁻¹ b⁻¹]
    exact N.mul_mem hw (hnormal.conj_mem _ (N.inv_mem hw) b)
  have hright : (⁅w,b⁆ : D ≀ᵣ Q).right = 1 := by simp [commutatorElement_def,hb1]
  have hwb := commutatorElement_eq_one_iff_mul_comm.mp (trivial hcomm hright)
  have he := congrArg (fun z : D ≀ᵣ Q => z.left (1:Q)) hwb
  have hi : w.right⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have hval : w.left 1 = a * w.left 1 := by
    simpa [b,lamp,baseHom,Pi.mulSingle_apply,hi,Ne.symm hi] using he
  exact ha (mul_right_cancel (show a * w.left 1 = 1 * w.left 1 by simpa using hval.symm))

private theorem base_normal {D Q : Type} [Group D] [Group Q] :
    (baseHom : (Q → D) →* D ≀ᵣ Q).range.Normal := by
  have h : (baseHom : (Q → D) →* D ≀ᵣ Q).range = rightHom.ker := by
    ext w
    constructor
    · rintro ⟨f,rfl⟩; rfl
    · intro hw
      change w.right = 1 at hw
      exact ⟨w.left,by cases w; simp_all [baseHom]⟩
  rw [h]; infer_instance

private theorem wreath_monolith {D Q : Type} [Group D] [Group Q] [IsSimpleGroup D] [Finite Q]
    (hp : commutator D = ⊤) {N : Subgroup (D ≀ᵣ Q)} (hn : N.Normal) (hne : N ≠ ⊥) :
    (baseHom : (Q → D) →* D ≀ᵣ Q).range ≤ N := by
  classical
  let : N.Normal := hn
  have transport (i : Q) (a : D) : lamp i a ∈ N ↔ lamp (1:Q) a ∈ N := by
    constructor
    · intro h
      have hh := hn.conj_mem _ h (inl i : D ≀ᵣ Q)⁻¹
      rw [←lamp_conjugate i a] at hh
      simpa [mul_assoc] using hh
    · intro h; rw [←lamp_conjugate]; exact hn.conj_mem _ h _
  let K := N.comap (lamp (1:Q))
  have hK : K.Normal := inferInstance
  rcases hK.eq_bot_or_eq_top with hbot | htop
  · exfalso
    apply hne
    apply trivial_of_disjoint_base hn
    intro f hf
    funext i
    have hcenter : f i ∈ Subgroup.center D := by
      apply Subgroup.mem_center_iff.mpr
      intro a
      have hc : ⁅baseHom f, lamp i a⁆ ∈ N := by
        rw [commutatorElement_def, mul_assoc, mul_assoc, ←mul_assoc (lamp i a) (baseHom f)⁻¹ (lamp i a)⁻¹]
        exact N.mul_mem hf (hn.conj_mem _ (N.inv_mem hf) _)
      have he : ⁅baseHom f, lamp i a⁆ = lamp i ⁅f i,a⁆ := by
        ext j
        · by_cases hij : i=j
          · subst j; simp [commutatorElement_def,baseHom,lamp]
          · simp [commutatorElement_def,baseHom,lamp,Pi.mulSingle_apply,Ne.symm hij]
        · simp [commutatorElement_def,baseHom,lamp]
      rw [he] at hc
      have hmem : ⁅f i,a⁆ ∈ K := (transport _ _).mp hc
      rw [hbot] at hmem
      exact (commutatorElement_eq_one_iff_mul_comm.mp hmem).symm
    have hz : Subgroup.center D = ⊥ := simple_perfect_radicalFree hp _ inferInstance
      (fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp y.2) x))
    rw [hz] at hcenter
    exact hcenter
  · rintro _ ⟨f,rfl⟩
    change f ∈ N.comap baseHom
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    exact (transport i (f i)).mpr (show f i ∈ K by rw [htop]; exact Subgroup.mem_top _)

private abbrev transposition (i j : Fin 5) := Equiv.swap i j
private def doubleSwap : A5 := ⟨transposition 0 1 * transposition 2 3, by
  change Equiv.Perm.sign _ = 1
  rw [map_mul, Equiv.Perm.sign_swap (by decide : (0:Fin 5) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (2:Fin 5) ≠ 3)]; norm_num⟩
private def tripleCycle : A5 := ⟨transposition 1 2 * transposition 2 4, by
  change Equiv.Perm.sign _ = 1
  rw [map_mul, Equiv.Perm.sign_swap (by decide : (1:Fin 5) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (2:Fin 5) ≠ 4)]; norm_num⟩

private theorem explicit_two_A5 : let t : Finset A5 := {doubleSwap,tripleCycle}; t.card ≤ 2 ∧ Subgroup.closure (t:Set A5) = ⊤ := by
  classical
  let t : Finset A5 := {doubleSwap,tripleCycle}
  let K := Subgroup.closure (t : Set A5)
  have h2 : orderOf doubleSwap = 2 := orderOf_eq_prime (by decide) (by decide)
  have h3 : orderOf tripleCycle = 3 := orderOf_eq_prime (by decide) (by decide)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : orderOf (doubleSwap*tripleCycle) = 5 := orderOf_eq_prime (by decide) (by decide)
  have ha : doubleSwap ∈ K := Subgroup.subset_closure (by simp [t])
  have hb : tripleCycle ∈ K := Subgroup.subset_closure (by simp [t])
  have hd2 := K.orderOf_dvd_natCard ha
  have hd3 := K.orderOf_dvd_natCard hb
  have hd5 := K.orderOf_dvd_natCard (K.mul_mem ha hb)
  rw [h2] at hd2; rw [h3] at hd3; rw [h5] at hd5
  have hkpos : 0 < Nat.card K := Nat.card_pos
  have hk30 : 30 ∣ Nat.card K :=
    (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3) hd5
  have hklo := Nat.le_of_dvd hkpos hk30
  have ht60 : Nat.card A5 = 60 := by
    have hh := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
    rw [hperm] at hh
    change 2 * Nat.card A5 = 120 at hh
    omega
  have hidx := K.index_mul_card
  rw [ht60] at hidx
  have hidxlo : 0 < K.index := by
    by_contra h
    have hz : K.index = 0 := by omega
    simp [hz] at hidx
  have hidxhi : K.index ≤ 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul (show 3 ≤ K.index by omega) hklo
    omega
  refine ⟨?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · by_cases h : K.index = 1
    · exact K.index_eq_one.mp h
    have hn := K.normal_of_index_eq_two (show K.index = 2 by omega)
    rcases hn.eq_bot_or_eq_top with hbot | htop
    · rw [hbot] at ha
      have he : doubleSwap = 1 := ha
      exact False.elim ((by decide : doubleSwap ≠ 1) he)
    · exact htop

private theorem two_generate_A5 : ∃ t : Finset A5, t.card ≤ 2 ∧ Subgroup.closure (t:Set A5) = ⊤ :=
  ⟨_,explicit_two_A5⟩


private theorem regular_shift {D Q : Type} [Group D] [Group Q] (t i : Q) (a : D) :
    (inl t : D ≀ᵣ Q) * lamp i a * (inl t)⁻¹ = lamp (t*i) a := by
  classical
  ext j
  · by_cases hj : j = t*i
    · subst j; simp [lamp,baseHom]
    · have hh : t⁻¹*j ≠ i := by
        intro he; apply hj
        calc j = t*(t⁻¹*j) := by simp
             _ = t*i := by rw [he]
      simp [lamp,baseHom,Pi.mulSingle_apply,hj,hh]
  · simp [lamp,baseHom]

private theorem coordinate_conjugation {D Q : Type} [Group D] [Group Q] (f : Q → D) (i : Q) (z : D) :
    baseHom f * lamp i z * (baseHom f)⁻¹ = lamp i (f i*z*(f i)⁻¹) := by
  classical
  ext j
  · by_cases hi : i=j
    · subst j; simp [baseHom,lamp]
    · simp [baseHom,lamp,Pi.mulSingle_apply,Ne.symm hi]
  · simp [baseHom,lamp]

private theorem exists_noninvolution {Q : Type} [Group Q] [Nontrivial Q]
    (hp : commutator Q = ⊤) : ∃ u : Q, u*u ≠ 1 := by
  by_contra! h
  have self_inv (x : Q) : x⁻¹ = x := by
    calc x⁻¹ = x⁻¹*(x*x) := by rw [h,mul_one]
         _ = x := by simp
  have comm (a b : Q) : a*b = b*a := by
    rw [←self_inv (a*b),mul_inv_rev,self_inv,self_inv]
  have hb := (commutator_eq_bot_iff Q).mpr ⟨⟨comm⟩⟩
  exact top_ne_bot (hp.symm.trans hb)

-- Two noncommuting values can share one base generator. Translating its support
-- yields a nontrivial commutator supported at the single common coordinate.
private theorem packed_rank {Q : Type} [Group Q] [Finite Q] [Nontrivial Q]
    (hp : commutator Q = ⊤) (s : Finset Q) (hs : Subgroup.closure (s:Set Q) = ⊤) :
    ∃ v : Finset (A5 ≀ᵣ Q), v.card ≤ s.card+1 ∧ Subgroup.closure (v:Set (A5 ≀ᵣ Q)) = ⊤ := by
  classical
  obtain ⟨u,hu2⟩ := exists_noninvolution hp
  have hu : u ≠ 1 := by intro h; simp [h] at hu2
  have huu : u*u ≠ u := by intro h; exact hu (mul_left_cancel (show u*u=u*1 by simpa using h))
  let p : Q → A5 := Pi.mulSingle 1 doubleSwap * Pi.mulSingle u tripleCycle
  let q : Q → A5 := Pi.mulSingle u doubleSwap * Pi.mulSingle (u*u) tripleCycle
  let v := insert (baseHom p) (s.image (inl : Q →* A5 ≀ᵣ Q))
  let K := Subgroup.closure (v:Set (A5 ≀ᵣ Q))
  refine ⟨v,(Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1),?_⟩
  have ht : ∀ t : Q, (inl t : A5 ≀ᵣ Q) ∈ K := by
    have h : Subgroup.closure (s:Set Q) ≤ K.comap inl := (Subgroup.closure_le _).mpr
      (fun _ hh => Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hh)))
    rw [hs] at h; exact fun t => h (Subgroup.mem_top t)
  have hpK : baseHom p ∈ K := Subgroup.subset_closure (Finset.mem_insert_self _ _)
  have hqK : baseHom q ∈ K := by
    have hh := K.mul_mem (K.mul_mem (ht u) hpK) (K.inv_mem (ht u))
    have h1 : baseHom p = lamp (1:Q) doubleSwap * lamp u tripleCycle := map_mul baseHom _ _
    have h2 : baseHom q = lamp u doubleSwap * lamp (u*u) tripleCycle := map_mul baseHom _ _
    rw [h2,←lamp_conjugate u doubleSwap,←regular_shift u u tripleCycle]
    rw [h1] at hh
    convert hh using 1; group
  have hpu : p u = tripleCycle := by simp [p,hu]
  have hqu : q u = doubleSwap := by simp [q,Ne.symm huu]
  let e := Pi.evalMonoidHom (fun _ : Q => A5) u
  let B := K.comap baseHom
  have hall : B.map e = ⊤ := by
    apply top_unique
    rw [←explicit_two_A5.2, Subgroup.closure_le]
    intro a ha
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨q,hqK,hqu⟩
    · exact ⟨p,hpK,hpu⟩
  let J := K.comap (lamp u)
  have normJ : J.Normal := by
    constructor
    intro z hz a
    have hm : a ∈ B.map e := by rw [hall]; exact Subgroup.mem_top _
    obtain ⟨f,hf,he⟩ := hm
    change f u = a at he
    change lamp u (a*z*a⁻¹) ∈ K
    rw [←he,←coordinate_conjugation]
    exact K.mul_mem (K.mul_mem hf hz) (K.inv_mem hf)
  have hsingle : ⁅baseHom p,baseHom q⁆ = lamp u ⁅tripleCycle,doubleSwap⁆ := by
    ext j
    · by_cases h : j=u
      · subst j; simp [commutatorElement_def,baseHom,lamp,hpu,hqu]
      · by_cases h1 : j=1
        · subst j; simp [commutatorElement_def,baseHom,lamp,p,q,Pi.mulSingle_apply,h,Ne.symm hu2]
        · simp [commutatorElement_def,baseHom,lamp,p,Pi.mulSingle_apply,h,h1]
    · simp [commutatorElement_def,baseHom,lamp]
  have hnJ : J ≠ ⊥ := by
    have hh : ⁅tripleCycle,doubleSwap⁆ ∈ J := by
      change lamp u _ ∈ K
      rw [←hsingle,commutatorElement_def]
      exact K.mul_mem (K.mul_mem (K.mul_mem hpK hqK) (K.inv_mem hpK)) (K.inv_mem hqK)
    intro h; rw [h] at hh
    exact (by decide : tripleCycle*doubleSwap ≠ doubleSwap*tripleCycle)
      (commutatorElement_eq_one_iff_mul_comm.mp hh)
  have hJ : J = ⊤ := normJ.eq_bot_or_eq_top.resolve_left hnJ
  apply wreath_span K ht
  intro a
  have hh : lamp u a ∈ K := show a ∈ J by rw [hJ]; exact Subgroup.mem_top _
  have hx := K.mul_mem (K.mul_mem (K.inv_mem (ht u)) hh) (ht u)
  rw [←lamp_conjugate u a] at hx
  simpa [mul_assoc] using hx


private noncomputable def marked {Q : Type} [Group Q] (g : Q) (a : A5) : A5 ≀ᵣ Q :=
  lamp (1:Q) a * inl g
private theorem marked_right {Q : Type} [Group Q] (g : Q) (a : A5) : (marked g a).right = g := by
  simp [marked,lamp,baseHom]
private theorem marked_left {Q : Type} [Group Q] (g : Q) (a : A5) [DecidableEq Q] :
    (marked g a).left = Pi.mulSingle 1 a := by
  funext i
  by_cases hi : i=1 <;> simp [marked,lamp,baseHom,hi]

private theorem mark_orbit {Q : Type} [Group Q] [Finite Q] (g : Q) (a : A5)
    {K : Subgroup (A5 ≀ᵣ Q)} (hk : marked g a ∈ K) :
    ∃ f : Q → A5, baseHom f ∈ K ∧ f 1 = a ∧ ∀ i, i ∉ Subgroup.zpowers g → f i = 1 := by
  classical
  let w := marked g a
  have right (n : ℕ) : (w^n).right = g^n := by
    change rightHom (w^n) = g^n
    rw [map_pow]; exact congrArg (·^n) (marked_right g a)
  have step (n : ℕ) (j : Q) : (w^(n+1)).left j = (w^n).left j * (if j = g^n then a else 1) := by
    rw [pow_succ,mul_left,Pi.mul_apply,right, show w.left = Pi.mulSingle 1 a from marked_left g a]
    by_cases h : j=g^n
    · simp [h]
    · have hh : (g^n)⁻¹*j ≠ 1 := fun z => h (inv_mul_eq_one.mp z).symm
      simp [h,hh]
  have off (n : ℕ) (j : Q) (hj : j ∉ Subgroup.zpowers g) : (w^n).left j = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : j ≠ g^n := fun he => hj (he ▸ Subgroup.npow_mem_zpowers g n)
      rw [step,if_neg h,ih,mul_one]
  have atOne (n : ℕ) (hn : n+1 ≤ orderOf g) : (w^(n+1)).left 1 = a := by
    induction n with
    | zero => simpa [w] using congrFun (marked_left g a) 1
    | succ n ih =>
      have hne : (1:Q) ≠ g^(n+1) := by
        intro he
        have hdiv := (orderOf_dvd_iff_pow_eq_one).mpr he.symm
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
        omega
      rw [step,if_neg hne,mul_one,ih (by omega)]
  have hpos : 0 < orderOf g := orderOf_pos g
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let v := w ^ orderOf g
  have hv : v.right = 1 := (right _).trans (pow_orderOf_eq_one _)
  have he : baseHom v.left = v := by cases h : v with | mk l r => simp_all [baseHom]
  refine ⟨v.left, he.symm ▸ K.pow_mem hk _, ?_,off _⟩
  change (w^(orderOf g)).left 1 = a
  rw [hn]; exact atOne n (by omega)

private def goodMark (z : A5) : Prop :=
  let c := ⁅tripleCycle,doubleSwap⁆
  z = c ∨ z = c^2 ∨ z = c^3 ∨ z = c^4

private theorem good_nontrivial {z : A5} (hz : goodMark z) : z ≠ 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
private theorem good_step {z : A5} (hz : goodMark z) : goodMark ⁅z,doubleSwap⁆ := by
  rcases hz with rfl | rfl | rfl | rfl <;> unfold goodMark <;> decide

private theorem central_for_support {Q : Type} [Group Q] (s : Finset Q) (hs : Subgroup.closure (s:Set Q) = ⊤)
    {j : Q} (hj : ∀ g ∈ s, j ∈ Subgroup.zpowers g) : j ∈ Subgroup.center Q := by
  have h : Subgroup.closure (s:Set Q) ≤ Subgroup.centralizer {j} := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hj g hg)
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [←hn]
    exact (Commute.refl g).zpow_left n
  rw [hs] at h
  apply Subgroup.mem_center_iff.mpr
  intro x
  exact (Subgroup.mem_centralizer_iff.mp (h (Subgroup.mem_top x)) j (Set.mem_singleton _)).symm

private theorem lamp_full_from_mark {Q : Type} [Group Q] (K : Subgroup (A5 ≀ᵣ Q))
    (a : Q) (ev : ∀ z : A5, ∃ f : Q → A5, baseHom f ∈ K ∧ f a = z)
    (marker : ∃ c : A5, c ≠ 1 ∧ lamp a c ∈ K) : ∀ z : A5, lamp a z ∈ K := by
  let J := K.comap (lamp a)
  have hn : J.Normal := by
    constructor
    intro z hz b
    obtain ⟨f,hf,he⟩ := ev b
    change lamp a (b*z*b⁻¹) ∈ K
    rw [←he,←coordinate_conjugation]
    exact K.mul_mem (K.mul_mem hf hz) (K.inv_mem hf)
  obtain ⟨c,hc,hK⟩ := marker
  rcases hn.eq_bot_or_eq_top with h | h
  · change c ∈ J at hK
    rw [h] at hK
    exact False.elim (hc hK)
  · intro z; exact show z ∈ J by rw [h]; exact Subgroup.mem_top _

private theorem lamp_move {Q : Type} [Group Q] (w : A5 ≀ᵣ Q) (z : A5) :
    w * lamp (1:Q) z * w⁻¹ = lamp w.right (w.left w.right*z*(w.left w.right)⁻¹) := by
  have e : w = baseHom w.left * inl w.right := by ext <;> simp [baseHom]
  calc
    _ = (baseHom w.left * inl w.right) * lamp (1:Q) z * (baseHom w.left * inl w.right)⁻¹ :=
      congrArg (fun v : A5 ≀ᵣ Q => v * lamp (1:Q) z * v⁻¹) e
    _ = baseHom w.left * (inl w.right * lamp (1:Q) z * (inl w.right)⁻¹) * (baseHom w.left)⁻¹ := by group
    _ = _ := by rw [lamp_conjugate,coordinate_conjugation]

private theorem span_from_projecting_lamps {Q : Type} [Group Q] [Finite Q] (K : Subgroup (A5 ≀ᵣ Q))
    (hproj : ∀ i : Q, ∃ w ∈ K, w.right = i) (hlamp : ∀ a : A5, lamp (1:Q) a ∈ K) : K = ⊤ := by
  classical
  have coord (i : Q) (z : A5) : lamp i z ∈ K := by
    obtain ⟨w,hw,rfl⟩ := hproj i
    let a := (w.left w.right)⁻¹ * z * w.left w.right
    have h := K.mul_mem (K.mul_mem hw (hlamp a)) (K.inv_mem hw)
    rw [lamp_move] at h
    simpa [a,mul_assoc] using h
  have base (f : Q → A5) : baseHom f ∈ K := by
    change f ∈ K.comap baseHom
    exact Subgroup.pi_mem_of_mulSingle_mem f (fun i => coord i (f i))
  apply top_unique
  intro w _
  obtain ⟨v,hv,he⟩ := hproj w.right
  have h1 : (w*v⁻¹).right = 1 := by simp [he]
  have eq : baseHom (w*v⁻¹).left = w*v⁻¹ := by
    apply RegularWreathProduct.ext <;> first | rfl | exact h1.symm
  have h := base (w*v⁻¹).left
  rw [eq] at h
  simpa [mul_assoc] using K.mul_mem h hv

-- Lift a marked generating set without adding any generators. Powers of the lifts mark
-- precisely cyclic orbits. Repeated commutators concentrate a nontrivial value at their
-- intersection, which is trivial in the centerless case.
private theorem centerless_rank {Q : Type} [Group Q] [Finite Q] (hctr : Subgroup.center Q = ⊥)
    (s : Finset Q) (hs : Subgroup.closure (s:Set Q) = ⊤) (h2 : 2 ≤ s.card) :
    ∃ v : Finset (A5 ≀ᵣ Q), v.card ≤ s.card ∧ Subgroup.closure (v:Set (A5 ≀ᵣ Q)) = ⊤ := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h2
  let label (g : Q) := if g=a then tripleCycle else doubleSwap
  let lift (g : Q) := marked g (label g)
  let v := s.image lift
  let K := Subgroup.closure (v:Set (A5 ≀ᵣ Q))
  let B := K.comap baseHom
  have hh (g : Q) (hg : g∈s) : lift g ∈ K := Subgroup.subset_closure (Finset.mem_image_of_mem lift hg)
  have proj : K.map rightHom = ⊤ := by
    apply top_unique
    rw [←hs,Subgroup.closure_le]
    intro g hg; exact ⟨lift g,hh g hg,marked_right _ _⟩
  have orb (g : Q) (hg : g∈s) := mark_orbit g (label g) (hh g hg)
  obtain ⟨fa,hfa,va,offa⟩ := orb a ha
  obtain ⟨fb,hfb,vb,offb⟩ := orb b hb
  simp [label,Ne.symm hab] at va vb
  have ev : ∀ z : A5, ∃ f : Q → A5, baseHom f ∈ K ∧ f 1 = z := by
    let e := Pi.evalMonoidHom (fun _ : Q => A5) 1
    have he : B.map e = ⊤ := by
      apply top_unique
      rw [←explicit_two_A5.2, Subgroup.closure_le]
      intro z hz
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨fb,hfb,vb⟩
      · exact ⟨fa,hfa,va⟩
    intro z; exact show z ∈ B.map e by rw [he]; exact Subgroup.mem_top _
  have br {f g : Q → A5} (hf : f∈B) (hg : g∈B) : (fun i => ⁅f i,g i⁆) ∈ B :=
    B.mul_mem (B.mul_mem (B.mul_mem hf hg) (B.inv_mem hf)) (B.inv_mem hg)
  have refineSupport (T : Finset Q) (hT : T ⊆ s.erase a) :
      ∃ f : Q → A5, f∈B ∧ goodMark (f 1) ∧ ∀ j, f j ≠ 1 →
         j ∈ Subgroup.zpowers a ∧ ∀ g ∈ T, j ∈ Subgroup.zpowers g := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun i => ⁅fa i,fb i⁆,br hfa hfb,?_,?_⟩
      · change goodMark ⁅fa 1,fb 1⁆
        rw [va,vb]; exact Or.inl rfl
      · intro j hj
        refine ⟨?_,by simp⟩
        by_contra hn
        exact hj (by simp [offa j hn,commutatorElement_def])
    | insert g T _ ih =>
      obtain ⟨f,hf,hgood,hcarry⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hT)
      have hg := Finset.mem_erase.mp (hT (Finset.mem_insert_self g T))
      obtain ⟨p,hp,vp,offp⟩ := orb g hg.2
      simp [label,hg.1] at vp
      refine ⟨fun i => ⁅f i,p i⁆,br hf hp,?_,?_⟩
      · change goodMark ⁅f 1,p 1⁆
        rw [vp]; exact good_step hgood
      · intro j hj
        have hjf : f j ≠ 1 := by intro he; exact hj (by simp [he,commutatorElement_def])
        have hjg : j ∈ Subgroup.zpowers g := by
          by_contra he; exact hj (by simp [offp j he,commutatorElement_def])
        obtain ⟨hja,hprev⟩ := hcarry j hjf
        exact ⟨hja,fun k hk => (Finset.mem_insert.mp hk).elim (fun h => h ▸ hjg) (hprev k)⟩
  obtain ⟨f,hf,good,carried⟩ := refineSupport (s.erase a) (fun _ h => h)
  have point (j : Q) (hj : f j ≠ 1) : j = 1 := by
    obtain ⟨hja,hall⟩ := carried j hj
    have hc := central_for_support s hs (j := j) (fun g hg => by
      by_cases he : g=a
      · simpa [he] using hja
      · exact hall g (Finset.mem_erase.mpr ⟨he,hg⟩))
    rw [hctr] at hc; exact hc
  have heq : baseHom f = lamp (1:Q) (f 1) := by
    ext j
    · by_cases hj : j=1
      · subst j; simp [baseHom,lamp]
      · have hfj : f j = 1 := by by_contra h; exact hj (point j h)
        simp [baseHom,lamp,hj,hfj]
    · rfl
  refine ⟨v,Finset.card_image_le,span_from_projecting_lamps K ?_ ?_⟩
  · intro i; exact show i ∈ K.map rightHom by rw [proj]; exact Subgroup.mem_top _
  · apply lamp_full_from_mark K 1 ev
    exact ⟨f 1,good_nontrivial good,heq ▸ hf⟩

private theorem centerless_rank_all {Q : Type} [Group Q] [Finite Q] (hctr : Subgroup.center Q = ⊥)
    (s : Finset Q) (hs : Subgroup.closure (s:Set Q) = ⊤) :
    ∃ v : Finset (A5 ≀ᵣ Q), v.card ≤ max 2 s.card ∧ Subgroup.closure (v:Set (A5 ≀ᵣ Q)) = ⊤ := by
  classical
  rcases subsingleton_or_nontrivial Q with htriv | hnontriv
  · let : Subsingleton Q := htriv
    have h0 : Subgroup.closure ((∅ : Finset Q):Set Q) = ⊤ := by
      apply top_unique; intro x _
      rw [Subsingleton.elim x (1:Q)]
      exact Subgroup.one_mem _
    obtain ⟨t,hcard,ht⟩ := two_generate_A5
    obtain ⟨u,hu,hgen⟩ := wreath_rank (∅ : Finset Q) t h0 ht
    simp only [Finset.card_empty,zero_add] at hu
    exact ⟨u,(hu.trans hcard).trans (le_max_left _ _),hgen⟩
  · let : Nontrivial Q := hnontriv
    let : Fintype Q := Fintype.ofFinite Q
    by_cases h2 : 2 ≤ s.card
    · obtain ⟨v,hv,hgen⟩ := centerless_rank hctr s hs h2
      exact ⟨v,hv.trans (le_max_right _ _),hgen⟩
    · obtain ⟨t,hst,ht⟩ := Finset.exists_superset_card_eq (show s.card ≤ 2 by omega)
        (show 2 ≤ Fintype.card Q from Fintype.one_lt_card)
      have hsize : 2 ≤ t.card := ht.ge
      have htgen : Subgroup.closure (t:Set Q) = ⊤ := top_unique (hs ▸ Subgroup.closure_mono (show (s:Set Q) ⊆ t from hst))
      obtain ⟨v,hv,hgen⟩ := centerless_rank hctr t htgen hsize
      exact ⟨v,(hv.trans ht.le).trans (le_max_left _ _),hgen⟩

/-- A nonempty direct power of A5 forms the unique minimal nontrivial normal subgroup. -/
private def a5Socle (G : Type) [Group G] : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (e : (I → A5) →* G),
    Injective e ∧ e.range.Normal ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → e.range ≤ N

/-- A uniform source only for perfect groups whose unique minimal normal subgroup is a power of A5. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (K : Type) [Group K] [Finite K], commutator K = ⊤ → a5Socle K →
      (∃ t : Finset K, t.card ≤ d ∧ Subgroup.closure (t : Set K) = ⊤) →
      ∃ f : Γ →* K, Surjective f

/-- The regular wreath cover preserves perfection, has this socle, and needs at most one additional generator once the allowed rank is at least two. -/
def H2 : Prop :=
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    ∀ s : Finset H, Subgroup.closure (s : Set H) = ⊤ →
      commutator (A5 ≀ᵣ H) = ⊤ ∧ a5Socle (A5 ≀ᵣ H) ∧
        (∃ u : Finset (A5 ≀ᵣ H), u.card ≤ max 2 (s.card + 1) ∧ Subgroup.closure (u : Set (A5 ≀ᵣ H)) = ⊤) ∧
        (Subgroup.center H = ⊥ → ∃ u : Finset (A5 ≀ᵣ H), u.card ≤ max 2 s.card ∧
          Subgroup.closure (u : Set (A5 ≀ᵣ H)) = ⊤)

theorem wreath_cover_checked : H2 := by
  intro H _ _ hp s hs
  have ha : commutator A5 = ⊤ := commutator_alternatingGroup_eq_top (by simp)
  refine ⟨wreath_perfect ha hp, ?_, ?_, fun hctr => centerless_rank_all hctr s hs⟩
  · exact ⟨H,inferInstance,inferInstance,baseHom,fun f g h => congrArg RegularWreathProduct.left h,
      base_normal, fun N hn hne => wreath_monolith ha hn hne⟩
  · rcases subsingleton_or_nontrivial H with htriv | hnontriv
    · let : Subsingleton H := htriv
      have h0 : Subgroup.closure ((∅ : Finset H):Set H) = ⊤ := by
        apply top_unique
        intro x _
        rw [Subsingleton.elim x (1:H)]
        exact Subgroup.one_mem _
      obtain ⟨t,hcard,ht⟩ := two_generate_A5
      obtain ⟨u,hu,hgen⟩ := wreath_rank (∅ : Finset H) t h0 ht
      simp only [Finset.card_empty,zero_add] at hu
      exact ⟨u,(hu.trans hcard).trans (le_max_left _ _),hgen⟩
    · let : Nontrivial H := hnontriv
      obtain ⟨u,hu,hgen⟩ := packed_rank hp s hs
      exact ⟨u,hu.trans (le_max_right _ _),hgen⟩

/-- The restriction also removes every target with a nontrivial abelian normal subgroup. -/
theorem socle_radical_free {G : Type} [Group G] (hs : a5Socle G) : radicalFree G := by
  obtain ⟨I,_,hi,e,he,_,hmin⟩ := hs
  obtain ⟨i⟩ := hi
  intro N hn hab
  by_contra hne
  let a : I → A5 := fun _ => doubleSwap
  let b : I → A5 := fun _ => tripleCycle
  have ha : e a ∈ N := hmin N hn hne ⟨a,rfl⟩
  have hb : e b ∈ N := hmin N hn hne ⟨b,rfl⟩
  have hm : e a * e b = e b * e a := congrArg Subtype.val (hab ⟨_,ha⟩ ⟨_,hb⟩)
  rw [←map_mul,←map_mul] at hm
  have h := congrFun (he hm) i
  exact (by decide : doubleSwap * tripleCycle ≠ tripleCycle * doubleSwap) h

/-- A single finitely generated perfect source for the monolithic targets at rank d
yields a single finitely generated perfect source for all the targets at the same rank. -/
theorem fixed_rank_transfer (d : ℕ) (hd : 2 ≤ d) (Γ : Type) [Group Γ]
    (fg : Group.FG Γ) (perf : commutator Γ = ⊤)
    (projects : ∀ (K : Type) [Group K] [Finite K], commutator K = ⊤ → a5Socle K →
      (∃ t : Finset K, t.card ≤ d ∧ Subgroup.closure (t:Set K) = ⊤) →
      ∃ f : Γ →* K, Surjective f) (covers : H2) :
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s:Set H) = ⊤) →
        ∃ g : P →* H, Surjective g := by
  classical
  obtain ⟨P,_,fgP,perfP,p,_,lift⟩ := NikolovLift.lift_perfect Γ fg perf
  refine ⟨P,inferInstance,fgP,perfP,?_⟩
  intro H _ _ hp ⟨s,hcard,hs⟩
  let : Group.IsPerfect H := ⟨hp⟩
  let Q := H ⧸ Subgroup.center H
  let q : H →* Q := QuotientGroup.mk' (Subgroup.center H)
  have hq : Surjective q := QuotientGroup.mk'_surjective _
  let t := s.image q
  have ht : Subgroup.closure (t : Set Q) = ⊤ := by
    dsimp [t]
    rw [Finset.coe_image,←MonoidHom.map_closure,hs,←MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hq
  have htd : t.card ≤ d := Finset.card_image_le.trans hcard
  obtain ⟨hw,hm,_,sharp⟩ := covers Q Group.IsPerfect.commutator_eq_top t ht
  obtain ⟨u,hbound,hgen⟩ := sharp (Group.IsPerfect.center_quotient_center_eq_bot H)
  obtain ⟨f,hf⟩ := projects (A5 ≀ᵣ Q) hw hm ⟨u,hbound.trans (max_le hd htd),hgen⟩
  have hfQ : Surjective ((rightHom : A5 ≀ᵣ Q →* Q).comp f) :=
    (show Surjective (rightHom : A5 ≀ᵣ Q →* Q) from fun x => ⟨inl x,rfl⟩).comp hf
  obtain ⟨g,hg,_⟩ := lift H Q q (rightHom.comp f) hq (QuotientGroup.ker_mk' _).le hp hfQ
  exact ⟨g,hg⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro universal covers d hd
  obtain ⟨Γ,_,fg,perf,projects⟩ := universal d hd
  exact fixed_rank_transfer d hd Γ fg perf projects covers

/-- The unique-minimal-normal-subgroup restriction also forces the center to be trivial. -/
theorem socle_center_eq_bot {G : Type} [Group G] (hs : a5Socle G) : Subgroup.center G = ⊥ :=
  socle_radical_free hs _ inferInstance
    (fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp y.2) x))

/-- In the centerless split, a uniform source for the abelian-normal-free branch already covers
the other branch and the unrestricted conjecture. -/
theorem from_centerless_radical_free (source :
    ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (K : Type) [Group K] [Finite K], commutator K = ⊤ → Subgroup.center K = ⊥ → radicalFree K →
        (∃ t : Finset K, t.card ≤ d ∧ Subgroup.closure (t : Set K) = ⊤) →
        ∃ f : Γ →* K, Surjective f) : type_of% @OMA.S_arxiv_2309_16252.main := by
  apply main _ wreath_cover_checked
  intro d hd
  obtain ⟨Γ,inst,fg,hp,huniv⟩ := source d hd
  exact ⟨Γ,inst,fg,hp,fun K _ _ hk hs ht =>
    huniv K hk (socle_center_eq_bot hs) (socle_radical_free hs) ht⟩

end OMA.R_arxiv_2309_16252_R3
