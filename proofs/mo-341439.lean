import OMAStatements.S_mo_341439
import Mathlib

-- Problem: mo-341439
-- Upstream: https://mathoverflow.net/questions/341439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.X341439
open OMA.S_mo_341439

theorem A_add_zero {R : CRing} (A : RAlg R) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem A_add_neg {R : CRing} (A : RAlg R) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem A_cancel {R : CRing} (A : RAlg R) (a b c : A.carrier) (h : A.add a b = A.add a c) :
    b = c := by
  have h2 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := by rw [h]
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

theorem A_self_zero {R : CRing} (A : RAlg R) (a : A.carrier) (h : A.add a a = a) : a = A.zero := by
  apply A_cancel A a
  rw [h, A_add_zero]

theorem A_mul_zero {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul a A.zero = A.zero := by
  apply A_self_zero
  rw [← A.left_distrib, A.zero_add]

theorem A_zero_mul {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, A_mul_zero]

theorem A_mul_one {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

theorem A_smul_zero_left {R : CRing} (A : RAlg R) (a : A.carrier) : A.smul R.zero a = A.zero := by
  apply A_self_zero
  rw [← A.add_smul, R.zero_add]

theorem A_smul_zero_right {R : CRing} (A : RAlg R) (r : R.carrier) : A.smul r A.zero = A.zero := by
  apply A_self_zero
  rw [← A.smul_add, A.zero_add]

theorem A_neg_unique {R : CRing} (A : RAlg R) (a b : A.carrier) (h : A.add b a = A.zero) :
    b = A.neg a := by
  apply A_cancel A a
  rw [A.add_comm a b, h, A_add_neg]

theorem A_neg_zero {R : CRing} (A : RAlg R) : A.neg A.zero = A.zero :=
  (A_neg_unique A A.zero A.zero (A.zero_add _)).symm

theorem sum_zero {R : CRing} (A : RAlg R) (l : List A.carrier) (h : ∀ x ∈ l, x = A.zero) :
    algListSum A l = A.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show A.add x (algListSum A xs) = A.zero
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), A.zero_add]

theorem sum_congr {R : CRing} (A : RAlg R) {β : Type} (L : List β) (f g : β → A.carrier)
    (h : ∀ y ∈ L, f y = g y) : algListSum A (L.map f) = algListSum A (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    show A.add (f x) (algListSum A (xs.map f)) = A.add (g x) (algListSum A (xs.map g))
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem mul_sum {R : CRing} (A : RAlg R) {β : Type} (c : A.carrier) (L : List β) (f : β → A.carrier) :
    A.mul c (algListSum A (L.map f)) = algListSum A (L.map (fun y => A.mul c (f y))) := by
  induction L with
  | nil => exact A_mul_zero A c
  | cons x xs ih =>
    show A.mul c (A.add (f x) (algListSum A (xs.map f))) =
      A.add (A.mul c (f x)) (algListSum A (xs.map (fun y => A.mul c (f y))))
    rw [A.left_distrib, ih]

theorem sum_single {R : CRing} (A : RAlg R) {α : Type} (L : List α) (hL : NoDup L) (x : α)
    (f : α → A.carrier) (hf : ∀ y ∈ L, y ≠ x → f y = A.zero) :
    (x ∈ L → algListSum A (L.map f) = f x) ∧ (x ∉ L → algListSum A (L.map f) = A.zero) := by
  induction hL with
  | nil => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  | @cons y ys hy hys ih =>
    have ih' := ih (fun z hz hzx => hf z (by simp [hz]) hzx)
    by_cases hyx : y = x
    · subst hyx
      have hrest := ih'.2 hy
      refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
      show A.add (f y) (algListSum A (ys.map f)) = f y
      rw [hrest, A_add_zero]
    · have hfy := hf y (by simp) hyx
      constructor
      · intro hx
        have hx' : x ∈ ys := by
          simp at hx
          rcases hx with hx | hx
          · exact absurd hx.symm hyx
          · exact hx
        show A.add (f y) (algListSum A (ys.map f)) = f x
        rw [hfy, ih'.1 hx', A.zero_add]
      · intro hx
        have hx' : x ∉ ys := fun h => hx (by simp [h])
        show A.add (f y) (algListSum A (ys.map f)) = A.zero
        rw [hfy, ih'.2 hx', A.zero_add]

theorem g1 (M : AbGrp) (χ ψ : M.carrier) : M.add (M.add χ ψ) (M.neg χ) = ψ := by
  rw [M.add_comm χ ψ, M.add_assoc, M.add_comm χ (M.neg χ), M.add_left_neg, M.add_comm, M.zero_add]

theorem g2 (M : AbGrp) (χ θ : M.carrier) : M.add χ (M.add θ (M.neg χ)) = θ := by
  rw [M.add_comm θ, ← M.add_assoc, M.add_comm χ (M.neg χ), M.add_left_neg, M.zero_add]

theorem coeff_zero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) (χ : M.carrier) :
    C.coeff A.zero χ = A.zero := by
  apply A_self_zero
  rw [← C.coeff_add, A.zero_add]

theorem coeff_neg {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) (a : A.carrier)
    (χ : M.carrier) : C.coeff (A.neg a) χ = A.neg (C.coeff a χ) := by
  apply A_neg_unique
  rw [← C.coeff_add, A.add_left_neg, coeff_zero]

theorem coeff_sum {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) {β : Type}
    (L : List β) (f : β → A.carrier) (χ : M.carrier) :
    C.coeff (algListSum A (L.map f)) χ = algListSum A (L.map (fun y => C.coeff (f y) χ)) := by
  induction L with
  | nil => exact coeff_zero C χ
  | cons x xs ih =>
    show C.coeff (A.add (f x) (algListSum A (xs.map f))) χ =
      A.add (C.coeff (f x) χ) (algListSum A (xs.map (fun y => C.coeff (f y) χ)))
    rw [C.coeff_add, ih]

theorem eig_self {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a : A.carrier} (h : IsEigen C χ a) : C.coeff a χ = a := by
  have h1 := h χ
  split at h1
  · exact h1
  · rename_i hne _
    exact absurd rfl hne

theorem eig_ne {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ ψ : M.carrier}
    {a : A.carrier} (h : IsEigen C χ a) (hne : ψ ≠ χ) : C.coeff a ψ = A.zero := by
  have h1 := h ψ
  split at h1
  · rename_i heq _
    exact absurd heq hne
  · exact h1

theorem mk_eig {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a : A.carrier} (h1 : C.coeff a χ = a) (h2 : ∀ ψ, ψ ≠ χ → C.coeff a ψ = A.zero) :
    IsEigen C χ a := by
  intro ψ
  split
  · rename_i h _
    subst h
    exact h1
  · rename_i h _
    exact h2 ψ h

theorem eig_zero_or {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a : A.carrier} (h : IsEigen C χ a) (hs : χ ∉ C.supp a) : a = A.zero := by
  rw [← eig_self h, C.supp_spec a χ hs]

theorem eig_zero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) (χ : M.carrier) :
    IsEigen C χ A.zero :=
  mk_eig (coeff_zero C χ) (fun ψ _ => coeff_zero C ψ)

theorem eig_add {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a b : A.carrier} (ha : IsEigen C χ a) (hb : IsEigen C χ b) : IsEigen C χ (A.add a b) := by
  apply mk_eig
  · rw [C.coeff_add, eig_self ha, eig_self hb]
  · intro ψ hψ
    rw [C.coeff_add, eig_ne ha hψ, eig_ne hb hψ, A.zero_add]

theorem eig_neg {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a : A.carrier} (ha : IsEigen C χ a) : IsEigen C χ (A.neg a) := by
  apply mk_eig
  · rw [coeff_neg, eig_self ha]
  · intro ψ hψ
    rw [coeff_neg, eig_ne ha hψ, A_neg_zero]

theorem eig_smul {R : CRing} {M : AbGrp} {A : RAlg R} {C : DiagCoaction M A} {χ : M.carrier}
    {a : A.carrier} (r : R.carrier) (ha : IsEigen C χ a) : IsEigen C χ (A.smul r a) := by
  apply mk_eig
  · rw [C.coeff_smul, eig_self ha]
  · intro ψ hψ
    rw [C.coeff_smul, eig_ne ha hψ, A_smul_zero_right]

theorem eig_sum {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) (χ : M.carrier)
    {β : Type} (L : List β) (f : β → A.carrier) (h : ∀ y ∈ L, IsEigen C χ (f y)) :
    IsEigen C χ (algListSum A (L.map f)) := by
  induction L with
  | nil => exact eig_zero C χ
  | cons x xs ih =>
    exact eig_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem eig_mul {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) (χ ψ : M.carrier)
    (a b : A.carrier) (ha : IsEigen C χ a) (hb : IsEigen C ψ b) :
    IsEigen C (M.add χ ψ) (A.mul a b) := by
  by_cases hs : χ ∈ C.supp a
  · have key : ∀ θ, C.coeff (A.mul a b) θ = A.mul a (C.coeff b (M.add θ (M.neg χ))) := by
      intro θ
      rw [C.coeff_mul, (sum_single A (C.supp a) (C.supp_nodup a) χ
        (fun ζ => A.mul (C.coeff a ζ) (C.coeff b (M.add θ (M.neg ζ))))
        (fun y _ hy => by show A.mul (C.coeff a y) _ = A.zero; rw [eig_ne ha hy, A_zero_mul])).1 hs]
      show A.mul (C.coeff a χ) _ = _
      rw [eig_self ha]
    apply mk_eig
    · rw [key, g1, eig_self hb]
    · intro θ hθ
      rw [key, eig_ne hb, A_mul_zero]
      intro h
      apply hθ
      rw [← h, g2]
  · rw [eig_zero_or ha hs, A_zero_mul]
    exact eig_zero C _

theorem hom_zero {R : CRing} {A1 A2 : RAlg R} (π : RAlgHom A1 A2) : π.fn A1.zero = A2.zero := by
  apply A_self_zero
  rw [← π.map_add, A1.zero_add]

theorem hom_neg {R : CRing} {A1 A2 : RAlg R} (π : RAlgHom A1 A2) (a : A1.carrier) :
    π.fn (A1.neg a) = A2.neg (π.fn a) := by
  apply A_neg_unique
  rw [← π.map_add, A1.add_left_neg, hom_zero]

theorem hom_smul_one {R : CRing} {A1 A2 : RAlg R} (π : RAlgHom A1 A2) (r : R.carrier) :
    π.fn (A1.smul r A1.one) = A2.smul r A2.one := by
  rw [π.map_smul, π.map_one]

theorem hom_sum {R : CRing} {A1 A2 : RAlg R} (π : RAlgHom A1 A2) {β : Type} (L : List β)
    (f : β → A1.carrier) :
    π.fn (algListSum A1 (L.map f)) = algListSum A2 (L.map (fun y => π.fn (f y))) := by
  induction L with
  | nil => exact hom_zero π
  | cons x xs ih =>
    show π.fn (A1.add (f x) (algListSum A1 (xs.map f))) =
      A2.add (π.fn (f x)) (algListSum A2 (xs.map (fun y => π.fn (f y))))
    rw [π.map_add, ih]

theorem equiv_eig {R : CRing} {M1 M2 : AbGrp} {A1 A2 : RAlg R}
    (CT : DiagCoaction M1 A1) (CS : DiagCoaction M2 A2) (χ0 : AbHom M1 M2) (π : RAlgHom A1 A2)
    (hE : IsEquivariantHom CT CS χ0 π) (n : M1.carrier) (a : A1.carrier) (ha : IsEigen CT n a) :
    IsEigen CS (χ0.fn n) (π.fn a) := by
  by_cases hs : n ∈ CT.supp a
  · apply mk_eig
    · rw [hE a, (sum_single A2 _ (CT.supp_nodup a) n _ ?_).1 hs]
      · rw [eig_self ha]
        split
        · rfl
        · rename_i h _
          exact absurd rfl h
      · intro y _ hy
        rw [eig_ne ha hy, hom_zero]
        split <;> rfl
    · intro ψ hψ
      rw [hE a, (sum_single A2 _ (CT.supp_nodup a) n _ ?_).1 hs]
      · split
        · rename_i h _
          exact absurd h.symm hψ
        · rfl
      · intro y _ hy
        rw [eig_ne ha hy, hom_zero]
        split <;> rfl
  · rw [eig_zero_or ha hs, hom_zero]
    exact eig_zero CS _

theorem part2 {R : CRing} {M : AbGrp} {AT AS : RAlg R}
       (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
       (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS)
       (hE : IsEquivariantHom CT CS χ0 π) (hT : IsTorsor CT) (hS : IsTorsor CS) (n : Int) :
         (∀ a, IsEigen CT n a → IsEigen CS (χ0.fn n) (π.fn a)) ∧
         (∀ a1 a2, IsEigen CT n a1 → IsEigen CT n a2 → π.fn a1 = π.fn a2 → a1 = a2) ∧
         (∀ b, IsEigen CS (χ0.fn n) b → ∃ a, IsEigen CT n a ∧ π.fn a = b) := by
  refine ⟨fun a ha => equiv_eig CT CS χ0 π hE n a ha, ?_, ?_⟩
  · intro a1 a2 h1 h2 hπ
    obtain ⟨pairs, hp, hsum⟩ := hT.2.2 (intAbGrp.neg n)
    have hd : IsEigen CT n (AT.add a1 (AT.neg a2)) := eig_add h1 (eig_neg h2)
    have hπd : π.fn (AT.add a1 (AT.neg a2)) = AS.zero := by
      rw [π.map_add, hom_neg, hπ, A_add_neg]
    have hz : ∀ p ∈ pairs, AT.mul (AT.add a1 (AT.neg a2)) p.1 = AT.zero := by
      intro p hp'
      have he : IsEigen CT intAbGrp.zero (AT.mul (AT.add a1 (AT.neg a2)) p.1) := by
        have := eig_mul CT _ _ _ _ hd (hp p hp').1
        have e : intAbGrp.add n (intAbGrp.neg n) = intAbGrp.zero := by
          show n + -n = 0
          omega
        rw [e] at this
        exact this
      obtain ⟨r, hr⟩ := hT.2.1 _ he
      have h3 : AS.smul r AS.one = AS.zero := by
        rw [← hom_smul_one π r, ← hr, π.map_mul, hπd, A_zero_mul]
      rw [hr, hS.1 r h3, A_smul_zero_left]
    have hd0 : AT.add a1 (AT.neg a2) = AT.zero := by
      rw [← A_mul_one AT (AT.add a1 (AT.neg a2)), ← hsum, mul_sum]
      apply sum_zero
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨p, hp', rfl⟩ := hx
      rw [← AT.mul_assoc, hz p hp', A_zero_mul]
    have h3 : AT.add (AT.add a1 (AT.neg a2)) a2 = AT.add AT.zero a2 := by rw [hd0]
    rw [AT.add_assoc, AT.add_left_neg, A_add_zero, AT.zero_add] at h3
    exact h3
  · intro b hb
    obtain ⟨pairs, hp, hsum⟩ := hT.2.2 n
    have hr : ∀ p : AT.carrier × AT.carrier, ∃ r : R.carrier,
        p ∈ pairs → AS.mul b (π.fn p.2) = AS.smul r AS.one := by
      intro p
      by_cases hp' : p ∈ pairs
      · have h1 := eig_mul CS _ _ _ _ hb (equiv_eig CT CS χ0 π hE _ _ (hp p hp').2)
        have e : M.add (χ0.fn n) (χ0.fn (intAbGrp.neg n)) = M.zero :=
          (χ0.map_add n (intAbGrp.neg n)).symm.trans ((congrArg χ0.fn
            (show intAbGrp.add n (intAbGrp.neg n) = intAbGrp.zero from by
              show n + -n = 0
              omega)).trans χ0.map_zero)
        rw [e] at h1
        obtain ⟨r, hr⟩ := hS.2.1 _ h1
        exact ⟨r, fun _ => hr⟩
      · exact ⟨R.zero, fun h => absurd h hp'⟩
    let rf : AT.carrier × AT.carrier → R.carrier := fun p => Classical.choose (hr p)
    have hrf : ∀ p, p ∈ pairs → AS.mul b (π.fn p.2) = AS.smul (rf p) AS.one :=
      fun p => Classical.choose_spec (hr p)
    have hb1 : b = algListSum AS (pairs.map (fun p => AS.mul b (π.fn (AT.mul p.1 p.2)))) := by
      calc b = AS.mul b (π.fn AT.one) := by rw [π.map_one, A_mul_one]
        _ = AS.mul b (π.fn (algListSum AT (pairs.map (fun p => AT.mul p.1 p.2)))) := by rw [hsum]
        _ = _ := by rw [hom_sum, mul_sum]
    refine ⟨algListSum AT (pairs.map (fun p => AT.smul (rf p) p.1)),
      eig_sum CT n _ _ (fun p hp' => eig_smul _ (hp p hp').1), ?_⟩
    rw [hom_sum]
    refine Eq.trans ?_ hb1.symm
    apply sum_congr
    intro p hp'
    rw [π.map_smul, π.map_mul, AS.mul_comm (π.fn p.1), ← AS.mul_assoc, hrf p hp',
      AS.smul_mul_left, AS.one_mul]

theorem part3 {R : CRing} {M : AbGrp} {A B : RAlg R} (C : DiagCoaction M A)
       (lam : GroupPoint M B) (α : RAlgHom A B) (χ : M.carrier) (s : A.carrier)
       (hs : IsEigen C χ s) : actEval C lam α s = B.mul (lam.val χ) (α.fn s) := by
  have hst := sum_single B (C.supp s) (C.supp_nodup s) χ
    (fun ψ => B.mul (lam.val ψ) (α.fn (C.coeff s ψ)))
    (fun y _ hy => by
      show B.mul (lam.val y) (α.fn (C.coeff s y)) = B.zero
      rw [eig_ne hs hy, hom_zero, A_mul_zero])
  by_cases h : χ ∈ C.supp s
  · show algListSum B _ = _
    rw [hst.1 h]
    show B.mul (lam.val χ) (α.fn (C.coeff s χ)) = _
    rw [eig_self hs]
  · show algListSum B _ = _
    rw [hst.2 h, eig_zero_or hs h, hom_zero, A_mul_zero]

theorem part1 {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) :
      (∀ a χ, IsEigen C χ (C.coeff a χ)) ∧
      (∀ (L : List M.carrier) (f : M.carrier → A.carrier),
         NoDup L →
         (∀ χ ∈ L, IsEigen C χ (f χ)) →
         (∀ χ ∈ L, C.coeff (algListSum A (L.map f)) χ = f χ) ∧
         (∀ χ, χ ∉ L → C.coeff (algListSum A (L.map f)) χ = A.zero)) ∧
      IsEigen C M.zero A.one ∧
      (∀ χ ψ a b, IsEigen C χ a → IsEigen C ψ b → IsEigen C (M.add χ ψ) (A.mul a b)) := by
  refine ⟨fun a χ => ?_, ?_, ?_, eig_mul C⟩
  · apply mk_eig
    · have h := C.coassoc a χ χ
      split at h
      · exact h
      · rename_i hne _
        exact absurd rfl hne
    · intro ψ hψ
      have h := C.coassoc a ψ χ
      split at h
      · rename_i heq _
        exact absurd heq hψ
      · exact h
  rotate_left
  · apply mk_eig
    · have h := C.coeff_one M.zero
      split at h
      · exact h
      · rename_i hne _
        exact absurd rfl hne
    · intro ψ hψ
      have h := C.coeff_one ψ
      split at h
      · rename_i heq _
        exact absurd heq hψ
      · exact h
  intro L f hL hf
  have key := fun χ => sum_single A L hL χ (fun y => C.coeff (f y) χ)
    (fun y hy hyx => eig_ne (hf y hy) (fun h => hyx h.symm))
  refine ⟨fun χ hχ => ?_, fun χ hχ => ?_⟩
  · rw [coeff_sum, (key χ).1 hχ]
    exact eig_self (hf χ hχ)
  · rw [coeff_sum, (key χ).2 hχ]

theorem ga_coeff (f : PolyF3) (hf : IsGaGroupLike f) :
    ∀ d k, 0 < k → f.bound < k + d → f.coeff k = f3Ring.zero := by
  intro d
  induction d with
  | zero => intro k _ hk; exact f.vanish k (by omega)
  | succ d ih =>
    intro k hk0 hk
    have h2 := ih (k + k) (by omega) (by omega)
    have h3 := hf k k
    rw [h2] at h3
    have key : ∀ x : Fin 3, (x.val * x.val) % 3 = 0 → x = ⟨0, by decide⟩ := by decide
    apply key
    rw [← h3]
    show binomNat (k + k) k % 3 * 0 % 3 = 0
    rw [Nat.mul_zero, Nat.zero_mod]

theorem polylin (terms : List (Fin 3 × PolyF3)) (h : ∀ p ∈ terms, IsGaGroupLike p.2) :
    polyLinCombCoeff terms 1 = f3Ring.zero := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, g⟩ := p
    show f3Ring.add (f3Ring.mul c (g.coeff 1)) (polyLinCombCoeff rest 1) = f3Ring.zero
    rw [ga_coeff g (h (c, g) (by simp)) (g.bound + 1) 1 (by omega) (by omega),
      ih (fun q hq => h q (by simp [hq]))]
    have key : ∀ c : Fin 3, Fin.val (f3Ring.add (f3Ring.mul c f3Ring.zero) f3Ring.zero) = 0 := by
      decide
    exact Fin.ext (key c)

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ x, P x := by
  intro x
  obtain ⟨v, hv⟩ := x
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | k + 2, hk => exact absurd hk (by omega)

abbrev mA : RAlg f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (f3Ring.zero, f3Ring.zero)
  one := (f3Ring.one, f3Ring.zero)
  add := fun a b => (f3Ring.add a.1 b.1, f3Ring.add a.2 b.2)
  neg := fun a => (f3Ring.neg a.1, f3Ring.neg a.2)
  mul := fun a b => (f3Ring.add (f3Ring.mul a.1 b.1) (f3Ring.mul a.2 b.2),
    f3Ring.add (f3Ring.mul a.1 b.2) (f3Ring.mul a.2 b.1))
  smul := fun r a => (f3Ring.mul r a.1, f3Ring.mul r a.2)
  add_assoc := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide +kernel
  add_comm := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2
    decide +kernel
  zero_add := by
    intro ⟨a1, a2⟩
    revert a1 a2
    decide +kernel
  add_left_neg := by
    intro ⟨a1, a2⟩
    revert a1 a2
    decide +kernel
  mul_assoc := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide +kernel
  mul_comm := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2
    decide +kernel
  one_mul := by
    intro ⟨a1, a2⟩
    revert a1 a2
    decide +kernel
  left_distrib := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide +kernel
  one_smul := by
    intro ⟨a1, a2⟩
    revert a1 a2
    decide +kernel
  mul_smul := by
    intro r s ⟨a1, a2⟩
    revert a1 a2 r s
    show ∀ r s a1 a2 : Fin 3, _
    decide +kernel
  smul_add := by
    intro r ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2 r
    show ∀ r a1 a2 b1 b2 : Fin 3, _
    decide +kernel
  add_smul := by
    intro r s ⟨a1, a2⟩
    revert a1 a2 r s
    show ∀ r s a1 a2 : Fin 3, _
    decide +kernel
  smul_mul_left := by
    intro r ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2 r
    show ∀ r a1 a2 b1 b2 : Fin 3, _
    decide +kernel

def mC : DiagCoaction z2AbGrp mA where
  coeff := fun a χ => if Fin.val χ = 0 then (Prod.fst a, f3Ring.zero) else (f3Ring.zero, Prod.snd a)
  supp := fun _ => [(⟨0, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2)]
  supp_nodup := fun _ => NoDup.cons (fun h => by cases h with | tail _ h => exact nomatch h)
    (NoDup.cons (fun h => nomatch h) NoDup.nil)
  supp_spec := by
    intro a χ h
    exfalso
    apply h
    clear h
    revert χ
    refine fin2_cases _ ?_ ?_
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  counit := by
    intro ⟨a1, a2⟩
    revert a1 a2
    decide +kernel
  coassoc := by
    intro ⟨a1, a2⟩ χ ψ
    revert a1 a2 χ ψ
    show ∀ (a1 a2 : Fin 3) (χ ψ : Fin 2), _
    decide +kernel
  coeff_add := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ χ
    revert a1 a2 b1 b2 χ
    show ∀ (a1 a2 b1 b2 : Fin 3) (χ : Fin 2), _
    decide +kernel
  coeff_smul := by
    intro r ⟨a1, a2⟩ χ
    revert r a1 a2 χ
    show ∀ (r a1 a2 : Fin 3) (χ : Fin 2), _
    decide +kernel
  coeff_one := by
    intro χ
    revert χ
    show ∀ (χ : Fin 2), _
    decide +kernel
  coeff_mul := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ χ
    revert a1 a2 b1 b2 χ
    show ∀ (a1 a2 b1 b2 : Fin 3) (χ : Fin 2), _
    decide +kernel

theorem part4a : ∃ (A : RAlg f3Ring) (C : DiagCoaction z2AbGrp A),
       IsTorsor C ∧
       ∃ t : A.carrier, IsEigen C ⟨1, by decide⟩ t ∧ t ≠ A.zero ∧ A.mul t t = A.one := by
  refine ⟨mA, mC, ⟨?_, ?_, ?_⟩, (f3Ring.zero, f3Ring.one), ?_, ?_, ?_⟩
  · intro r h
    have h2 := congrArg (fun p => Fin.val (Prod.fst p)) h
    change (Fin.val r * 1) % 3 = 0 at h2
    have hr := Fin.isLt r
    apply Fin.ext
    show Fin.val r = 0
    omega
  · intro ⟨a1, a2⟩ h
    have h1 := h ⟨1, by decide⟩
    clear h
    refine ⟨a1, ?_⟩
    revert h1
    revert a1 a2
    show ∀ (a1 a2 : Fin 3), _
    decide +kernel
  · intro χ
    refine ⟨[(if Fin.val χ = 0 then mA.one else (f3Ring.zero, f3Ring.one),
      if Fin.val χ = 0 then mA.one else (f3Ring.zero, f3Ring.one))], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      constructor
      · revert χ
        refine fin2_cases _ ?_ ?_ <;>
          (intro ψ; revert ψ; refine fin2_cases _ ?_ ?_ <;> rfl)
      · revert χ
        refine fin2_cases _ ?_ ?_ <;>
          (intro ψ; revert ψ; refine fin2_cases _ ?_ ?_ <;> rfl)
    · revert χ
      show ∀ (χ : Fin 2), _
      decide +kernel
  · intro ψ
    revert ψ
    refine fin2_cases _ ?_ ?_ <;> rfl
  · decide +kernel
  · decide +kernel

end OMA.X341439

theorem OMA.solution : type_of% @OMA.S_mo_341439.main := by
  refine ⟨fun C => OMA.X341439.part1 C, fun CT CS χ0 π hE hT hS n =>
    OMA.X341439.part2 CT CS χ0 π hE hT hS n, fun C lam α χ s hs => OMA.X341439.part3 C lam α χ s hs,
    OMA.X341439.part4a, ?_, ?_⟩
  · intro f hf k hk
    exact OMA.X341439.ga_coeff f hf (f.bound + 1) k hk (by omega)
  · intro terms hterms h
    have h1 := h 1
    rw [OMA.X341439.polylin terms hterms] at h1
    have h2 := congrArg Fin.val h1
    exact absurd h2 (by decide)
