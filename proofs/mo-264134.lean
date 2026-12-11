import OMAStatements.S_mo_264134
import Mathlib.Tactic

namespace OMA.P_mo_264134

open OMA.S_mo_264134

universe u

private noncomputable def tauAlgHom (k : Type u) [Field k] : Weyl k →ₐ[k] (Weyl k)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun b : Bool =>
    if b then MulOpposite.op (-y k) else MulOpposite.op (x k)), by
      intro a b hab
      cases hab
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte, Bool.false_eq_true]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add]
      congr 1
      have hrel : y k * x k = x k * y k + 1 := by
        simpa [x, y, map_mul, map_add, map_one] using
          RingQuot.mkAlgHom_rel k (WeylRel.weyl (k := k))
      calc x k * -y k = -(x k * y k) := mul_neg (x k) (y k)
        _ = -(y k * x k) + 1 := by rw [hrel]; abel
        _ = (-y k) * x k + 1 := congrArg (· + 1) (neg_mul (y k) (x k)).symm⟩

private lemma tauAlgHom_x (k : Type u) [Field k] :
    tauAlgHom k (x k) = MulOpposite.op (x k) := by
  simp [tauAlgHom, x]

private lemma tauAlgHom_y (k : Type u) [Field k] :
    tauAlgHom k (y k) = MulOpposite.op (-y k) := by
  simp [tauAlgHom, y]

private noncomputable def tauLin (k : Type u) [Field k] : Weyl k →ₗ[k] Weyl k :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp (tauAlgHom k).toLinearMap

private lemma tauLin_one (k : Type u) [Field k] : tauLin k 1 = 1 := by
  simp [tauLin]

private lemma tauLin_x (k : Type u) [Field k] : tauLin k (x k) = x k := by
  simp [tauLin, tauAlgHom_x]

private lemma tauLin_y (k : Type u) [Field k] : tauLin k (y k) = -y k := by
  simp [tauLin, tauAlgHom_y]

private lemma tauLin_mul (k : Type u) [Field k] (a b : Weyl k) :
    tauLin k (a * b) = tauLin k b * tauLin k a := by
  simp only [tauLin, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_mul]
  rfl

private lemma tauLin_invol (k : Type u) [Field k] (a : Weyl k) :
    tauLin k (tauLin k a) = a := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylRel k) a
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, tauLin_one]
  | grade1 b =>
    cases b
    · change tauLin k (tauLin k (x k)) = x k
      rw [tauLin_x, tauLin_x]
    · change tauLin k (tauLin k (y k)) = y k
      rw [tauLin_y, map_neg, tauLin_y, neg_neg]
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [map_mul, tauLin_mul, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private noncomputable def tau (k : Type u) [Field k] : G k :=
  ⟨LinearEquiv.ofLinearMap (tauLin k) (tauLin k)
      (by ext a; exact tauLin_invol k a) (by ext a; exact tauLin_invol k a),
    ⟨tauLin_one k, Or.inr (tauLin_mul k)⟩⟩

private lemma tau_mul_self (k : Type u) [Field k] : tau k * tau k = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro a
  exact tauLin_invol k a

private lemma tau_mem_stabilizer_of_le (k : Type u) [Field k] (V : Submodule k (Weyl k))
    (hle : Submodule.map (tau k).val.toLinearMap V ≤ V) : tau k ∈ stabilizer k V := by
  change Submodule.map (tau k).val.toLinearMap V = V
  apply le_antisymm hle
  intro v hv
  refine ⟨(tau k).val v, hle ⟨v, hv, rfl⟩, ?_⟩
  exact tauLin_invol k v

private lemma tau_mem_affine (k : Type u) [Field k] : tau k ∈ affine k := by
  apply tau_mem_stabilizer_of_le
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact Submodule.subset_span (by simp [tau, tauLin_one])
  · exact Submodule.subset_span (by simp [tau, tauLin_x])
  · rw [show (tau k).val.toLinearMap (y k) = -y k from tauLin_y k]
    exact Submodule.neg_mem _ (Submodule.subset_span (by simp))

private lemma adjoin_x_comm (k : Type u) [Field k] {u v : Weyl k}
    (hu : u ∈ Algebra.adjoin k ({x k} : Set (Weyl k)))
    (hv : v ∈ Algebra.adjoin k ({x k} : Set (Weyl k))) : u * v = v * u := by
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_singleton_iff.mp ha with rfl
    induction hv using Algebra.adjoin_induction with
    | mem b hb => rcases Set.mem_singleton_iff.mp hb with rfl; rfl
    | algebraMap r => exact (Algebra.commutes r (x k)).symm
    | add b c _ _ ihb ihc => simp [mul_add, add_mul, ihb, ihc]
    | mul b c _ _ ihb ihc => rw [← mul_assoc, ihb, mul_assoc, ihc, ← mul_assoc]
  | algebraMap r => exact Algebra.commutes r v
  | add a b _ _ iha ihb => simp [add_mul, mul_add, iha, ihb]
  | mul a b _ _ iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]

private lemma tau_mem_triangular (k : Type u) [Field k] : tau k ∈ triangular k := by
  constructor
  · apply tau_mem_stabilizer_of_le
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Submodule.subset_span (by simp [tau, tauLin_one])
    · exact Submodule.subset_span (by simp [tau, tauLin_x])
  · apply tau_mem_stabilizer_of_le
    rw [Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨w, hw, rfl⟩
      have hfix : tauLin k w = w := by
        induction hw using Algebra.adjoin_induction with
        | mem u hu =>
          rcases Set.mem_singleton_iff.mp hu with rfl
          exact tauLin_x k
        | algebraMap r =>
          simp [Algebra.algebraMap_eq_smul_one, tauLin_one]
        | add u v _ _ ihu ihv =>
          simp [map_add, ihu, ihv]
        | mul u v hu hv ihu ihv =>
          rw [tauLin_mul, ihu, ihv]
          exact adjoin_x_comm k hv hu
      exact Submodule.mem_sup_left (by change tauLin k w ∈ _; rw [hfix]; exact hw)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rcases Set.mem_singleton_iff.mp hw with rfl
      rw [show (tau k).val.toLinearMap (y k) = -y k from tauLin_y k]
      exact Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.subset_span rfl))

private lemma mul_tau_mem_ordinary (k : Type u) [Field k] {g : G k} (hg : g ∉ ordinary k) :
    g * tau k ∈ ordinary k := by
  have hrev : ReversesMul k g.val := by
    rcases g.property.2 with hm | hr
    · exact absurd hm hg
    · exact hr
  intro a b
  change g.val (tauLin k (a * b)) = g.val (tauLin k a) * g.val (tauLin k b)
  rw [tauLin_mul, hrev]

private lemma tau_conj_mem_ordinary (k : Type u) [Field k] {h : G k} (hh : h ∈ ordinary k) :
    tau k * h * tau k ∈ ordinary k := by
  intro a b
  change tauLin k (h.val (tauLin k (a * b))) =
    tauLin k (h.val (tauLin k a)) * tauLin k (h.val (tauLin k b))
  rw [tauLin_mul, hh, tauLin_mul]

private lemma isAmalgam_of_invol {L : Type u} [Group L] (H A B : Subgroup L)
    (t : L) (ht2 : t * t = 1) (htA : t ∈ A) (htB : t ∈ B)
    (hcoset : ∀ g : L, g ∉ H → g * t ∈ H)
    (hconjH : ∀ h : L, h ∈ H → t * h * t ∈ H)
    (hamalg : IsAmalgam (A.subgroupOf H) (B.subgroupOf H)) :
    IsAmalgam A B := by
  classical
  intro D _ a b hab
  let aH : A.subgroupOf H →* D :=
    { toFun := fun x => a ⟨x.1.1, x.2⟩
      map_one' := a.map_one
      map_mul' := fun x y => a.map_mul ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ }
  let bH : B.subgroupOf H →* D :=
    { toFun := fun x => b ⟨x.1.1, x.2⟩
      map_one' := b.map_one
      map_mul' := fun x y => b.map_mul ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ }
  have habH : ∀ g : H, (ha : g ∈ A.subgroupOf H) → (hb : g ∈ B.subgroupOf H) →
      aH ⟨g, ha⟩ = bH ⟨g, hb⟩ :=
    fun g ha hb => hab g.1 ha hb
  obtain ⟨fH, ⟨hfHa, hfHb⟩, hfHuniq⟩ := hamalg D aH bH habH
  by_cases htH : t ∈ H
  · have hall : ∀ g : L, g ∈ H := by
      intro g
      by_contra hg
      have h1 : g * t * t ∈ H := H.mul_mem (hcoset g hg) htH
      rw [mul_assoc, ht2, mul_one] at h1
      exact hg h1
    let f : L →* D :=
      { toFun := fun g => fH ⟨g, hall g⟩
        map_one' := fH.map_one
        map_mul' := fun x y => fH.map_mul ⟨x, hall x⟩ ⟨y, hall y⟩ }
    refine ⟨f, ⟨fun x => hfHa ⟨⟨x.1, hall x.1⟩, x.2⟩, fun y => hfHb ⟨⟨y.1, hall y.1⟩, y.2⟩⟩, ?_⟩
    rintro f' ⟨hf'a, hf'b⟩
    have hf'H : f'.comp H.subtype = fH :=
      hfHuniq (f'.comp H.subtype) ⟨fun x => hf'a ⟨x.1.1, x.2⟩, fun y => hf'b ⟨y.1.1, y.2⟩⟩
    ext g
    exact congrArg (fun φ : H →* D => φ ⟨g, hall g⟩) hf'H
  · set d : D := a ⟨t, htA⟩
    have hdB : b ⟨t, htB⟩ = d := (hab t htA htB).symm
    have hd2 : d * d = 1 := by
      calc d * d = a (⟨t, htA⟩ * ⟨t, htA⟩) := (a.map_mul _ _).symm
        _ = a 1 := by congr 1; apply Subtype.ext; exact ht2
        _ = 1 := a.map_one
    have hconj : ∀ h : H, fH ⟨t * h.1 * t, hconjH h.1 h.2⟩ = d * fH h * d := by
      let φ₁ : H →* D :=
        { toFun := fun h => fH ⟨t * h.1 * t, hconjH h.1 h.2⟩
          map_one' := by
            have h1 : (⟨t * (1 : H).1 * t, hconjH (1 : H).1 (1 : H).2⟩ : H) = 1 := by
              apply Subtype.ext; simp [ht2]
            rw [h1, fH.map_one]
          map_mul' := fun x y => by
            have h1 : (⟨t * (x * y).1 * t, hconjH (x * y).1 (x * y).2⟩ : H) =
                ⟨t * x.1 * t, hconjH x.1 x.2⟩ * ⟨t * y.1 * t, hconjH y.1 y.2⟩ := by
              apply Subtype.ext
              change t * (x.1 * y.1) * t = t * x.1 * t * (t * y.1 * t)
              calc t * (x.1 * y.1) * t = t * x.1 * 1 * y.1 * t := by group
                _ = t * x.1 * (t * t) * y.1 * t := by rw [ht2]
                _ = t * x.1 * t * (t * y.1 * t) := by group
            rw [h1, fH.map_mul] }
      let φ₂ : H →* D :=
        { toFun := fun h => d * fH h * d
          map_one' := by simp [hd2]
          map_mul' := fun x y => by
            rw [fH.map_mul]
            calc d * (fH x * fH y) * d = d * fH x * 1 * fH y * d := by group
              _ = d * fH x * (d * d) * fH y * d := by rw [hd2]
              _ = (d * fH x * d) * (d * fH y * d) := by group }
      let aH_conj : A.subgroupOf H →* D :=
        { toFun := fun x => d * aH x * d
          map_one' := by simp [hd2]
          map_mul' := fun x y => by
            rw [aH.map_mul]
            calc d * (aH x * aH y) * d = d * aH x * 1 * aH y * d := by group
              _ = d * aH x * (d * d) * aH y * d := by rw [hd2]
              _ = (d * aH x * d) * (d * aH y * d) := by group }
      let bH_conj : B.subgroupOf H →* D :=
        { toFun := fun x => d * bH x * d
          map_one' := by simp [hd2]
          map_mul' := fun x y => by
            rw [bH.map_mul]
            calc d * (bH x * bH y) * d = d * bH x * 1 * bH y * d := by group
              _ = d * bH x * (d * d) * bH y * d := by rw [hd2]
              _ = (d * bH x * d) * (d * bH y * d) := by group }
      obtain ⟨_, _, huniq_conj⟩ := hamalg D aH_conj bH_conj (fun g ha hb => by
        simp [aH_conj, bH_conj, habH g ha hb])
      have hφ₁ : (∀ x : A.subgroupOf H, φ₁ x.1 = aH_conj x) ∧ (∀ y : B.subgroupOf H, φ₁ y.1 = bH_conj y) := by
        constructor
        · intro x
          have hmem : t * x.1.1 * t ∈ A := A.mul_mem (A.mul_mem htA x.2) htA
          change fH ⟨t * x.1.1 * t, _⟩ = d * a ⟨x.1.1, x.2⟩ * d
          rw [hfHa ⟨⟨t * x.1.1 * t, _⟩, hmem⟩]
          change a (⟨t, htA⟩ * ⟨x.1.1, x.2⟩ * ⟨t, htA⟩) = d * a ⟨x.1.1, x.2⟩ * d
          simp [d]
        · intro y
          have hmem : t * y.1.1 * t ∈ B := B.mul_mem (B.mul_mem htB y.2) htB
          change fH ⟨t * y.1.1 * t, _⟩ = d * b ⟨y.1.1, y.2⟩ * d
          rw [hfHb ⟨⟨t * y.1.1 * t, _⟩, hmem⟩]
          change b (⟨t, htB⟩ * ⟨y.1.1, y.2⟩ * ⟨t, htB⟩) = d * b ⟨y.1.1, y.2⟩ * d
          simp [hdB]
      have hφ₂ : (∀ x : A.subgroupOf H, φ₂ x.1 = aH_conj x) ∧ (∀ y : B.subgroupOf H, φ₂ y.1 = bH_conj y) :=
        ⟨fun x => by simp [φ₂, aH_conj, hfHa x], fun y => by simp [φ₂, bH_conj, hfHb y]⟩
      have h12 : φ₁ = φ₂ := (huniq_conj φ₁ hφ₁).trans (huniq_conj φ₂ hφ₂).symm
      exact fun h => congrArg (fun φ : H →* D => φ h) h12
    have hmul_not_mem : ∀ {x y : L}, x ∉ H → y ∉ H → x * y ∈ H := by
      intro x y hx hy
      have h1 : (x * t) * (t * (y * t) * t) ∈ H :=
        H.mul_mem (hcoset x hx) (hconjH (y * t) (hcoset y hy))
      have heq : (x * t) * (t * (y * t) * t) = x * y := by
        calc (x * t) * (t * (y * t) * t) = x * (t * t) * y * (t * t) := by group
          _ = x * y := by rw [ht2]; group
      rwa [heq] at h1
    let fFun : L → D := fun g =>
      if hg : g ∈ H then fH ⟨g, hg⟩ else fH ⟨g * t, hcoset g hg⟩ * d
    let f : L →* D :=
      { toFun := fFun
        map_one' := by
          simp only [fFun, H.one_mem, ↓reduceDIte]
          exact fH.map_one
        map_mul' := fun x y => by
          by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
          · have hxy : x * y ∈ H := H.mul_mem hx hy
            simp only [fFun, hx, hy, hxy, ↓reduceDIte]
            exact fH.map_mul ⟨x, hx⟩ ⟨y, hy⟩
          · have hxy : x * y ∉ H := by
              intro h; apply hy
              simpa using H.mul_mem (H.inv_mem hx) h
            simp only [fFun, hx, hy, hxy, ↓reduceDIte]
            have heq : (⟨x * y * t, hcoset (x * y) hxy⟩ : H) =
                ⟨x, hx⟩ * ⟨y * t, hcoset y hy⟩ := by
              apply Subtype.ext; exact mul_assoc x y t
            rw [heq, fH.map_mul, mul_assoc]
          · have hxy : x * y ∉ H := by
              intro h; apply hx
              simpa using H.mul_mem h (H.inv_mem hy)
            simp only [fFun, hx, hy, hxy, ↓reduceDIte]
            have hconj_y := hconj ⟨y, hy⟩
            have heq : (⟨x * y * t, hcoset (x * y) hxy⟩ : H) =
                ⟨x * t, hcoset x hx⟩ * ⟨t * y * t, hconjH y hy⟩ := by
              apply Subtype.ext
              calc x * y * t = x * 1 * y * t := by group
                _ = x * (t * t) * y * t := by rw [ht2]
                _ = (x * t) * (t * y * t) := by group
            rw [heq, fH.map_mul, hconj_y]
            calc fH ⟨x * t, hcoset x hx⟩ * (d * fH ⟨y, hy⟩ * d) * d
                = fH ⟨x * t, hcoset x hx⟩ * d * fH ⟨y, hy⟩ * (d * d) := by group
              _ = fH ⟨x * t, hcoset x hx⟩ * d * fH ⟨y, hy⟩ := by rw [hd2, mul_one]
          · have hxy : x * y ∈ H := hmul_not_mem hx hy
            simp only [fFun, hx, hy, hxy, ↓reduceDIte]
            have hconj_yt := hconj ⟨y * t, hcoset y hy⟩
            have heq : (⟨x * y, hxy⟩ : H) =
                ⟨x * t, hcoset x hx⟩ * ⟨t * (y * t) * t, hconjH (y * t) (hcoset y hy)⟩ := by
              apply Subtype.ext
              calc x * y = x * 1 * y * 1 := by group
                _ = x * (t * t) * y * (t * t) := by rw [ht2]
                _ = (x * t) * (t * (y * t) * t) := by group
            rw [heq, fH.map_mul, hconj_yt]
            group }
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x
      change fFun x.1 = a x
      by_cases hx : x.1 ∈ H
      · simp only [fFun, hx, ↓reduceDIte]
        exact hfHa ⟨⟨x.1, hx⟩, x.2⟩
      · simp only [fFun, hx, ↓reduceDIte]
        have hxtA : x.1 * t ∈ A := A.mul_mem x.2 htA
        rw [hfHa ⟨⟨x.1 * t, hcoset x.1 hx⟩, hxtA⟩]
        change a (x * ⟨t, htA⟩) * a ⟨t, htA⟩ = a x
        rw [a.map_mul, mul_assoc, show a ⟨t, htA⟩ * a ⟨t, htA⟩ = 1 from hd2, mul_one]
    · intro y
      change fFun y.1 = b y
      by_cases hy : y.1 ∈ H
      · simp only [fFun, hy, ↓reduceDIte]
        exact hfHb ⟨⟨y.1, hy⟩, y.2⟩
      · simp only [fFun, hy, ↓reduceDIte]
        have hytB : y.1 * t ∈ B := B.mul_mem y.2 htB
        rw [hfHb ⟨⟨y.1 * t, hcoset y.1 hy⟩, hytB⟩]
        change b (y * ⟨t, htB⟩) * d = b y
        rw [b.map_mul, ← hdB, mul_assoc, show b ⟨t, htB⟩ * b ⟨t, htB⟩ = 1 by rw [hdB]; exact hd2, mul_one]
    · rintro f' ⟨hf'a, hf'b⟩
      have hf'H : f'.comp H.subtype = fH :=
        hfHuniq (f'.comp H.subtype) ⟨fun x => hf'a ⟨x.1.1, x.2⟩, fun y => hf'b ⟨y.1.1, y.2⟩⟩
      have hf't : f' t = d := hf'a ⟨t, htA⟩
      ext g
      change f' g = fFun g
      by_cases hg : g ∈ H
      · simp only [fFun, hg, ↓reduceDIte]
        exact congrArg (fun φ : H →* D => φ ⟨g, hg⟩) hf'H
      · simp only [fFun, hg, ↓reduceDIte]
        have h1 : f' (g * t) = fH ⟨g * t, hcoset g hg⟩ :=
          congrArg (fun φ : H →* D => φ ⟨g * t, hcoset g hg⟩) hf'H
        calc f' g = f' (g * (t * t)) := by rw [ht2, mul_one]
          _ = f' (g * t) * f' t := by rw [← mul_assoc, f'.map_mul]
          _ = fH ⟨g * t, hcoset g hg⟩ * d := by rw [h1, hf't]

lemma main_proof : type_of% @OMA.S_mo_264134.main := by
  intro k _ _ hamalg
  exact isAmalgam_of_invol (ordinary k) (affine k) (triangular k) (tau k)
    (tau_mul_self k) (tau_mem_affine k) (tau_mem_triangular k)
    (fun _ hg => mul_tau_mem_ordinary k hg)
    (fun _ hh => tau_conj_mem_ordinary k hh) hamalg

end OMA.P_mo_264134

theorem OMA.solution : type_of% @OMA.S_mo_264134.main :=
  OMA.P_mo_264134.main_proof
