import OMAStatements.S_mo_348223
import Mathlib

open OMA.S_mo_348223

namespace OMA.P_mo_348223

def ev {α K : Type*} [Group K] (f : α → K) (w : GenWord α) : K :=
  (w.map fun p => if p.2 then f p.1 else (f p.1)⁻¹).prod

theorem ev_append {α K : Type*} [Group K] (f : α → K) (u v : GenWord α) :
    ev f (u ++ v) = ev f u * ev f v := by simp [ev, List.prod_append]

def lift {α K : Type*} [Group K] {R : GenWord α → GenWord α → Prop}
    (f : α → K) (h : ∀ {u v}, R u v → ev f u = ev f v) : PresentedGrp α R →* K where
  toFun := Quot.lift (ev f) (fun _ _ r => by
    induction r with
    | rel r => exact h r
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | mul_left _ _ ih => simp [ev_append, ih]
    | mul_right _ _ ih => simp [ev_append, ih]
    | inv_right a b => cases b <;> simp [ev])
  map_one' := rfl
  map_mul' x y := Quot.inductionOn x fun u => Quot.inductionOn y fun v => ev_append f u v

@[simp] theorem lift_of {α K : Type*} [Group K] {R : GenWord α → GenWord α → Prop}
    (f : α → K) (h : ∀ {u v}, R u v → ev f u = ev f v) (a : α) :
    lift f h (PresentedGrp.of a) = f a := by change ev f [(a,true)] = _; simp [ev]

theorem rel_eq {α : Type*} {R : GenWord α → GenWord α → Prop} {u v} (h : R u v) :
    ev (PresentedGrp.of (R := R)) u = ev PresentedGrp.of v := by
  have toQuot (w : GenWord α) : ev (PresentedGrp.of (R := R)) w = Quot.mk (PresRel R) w := by
    induction w with
    | nil => rfl
    | cons p w ih =>
      obtain ⟨a,b⟩ := p
      have step := ev_append (PresentedGrp.of (R := R)) [(a,b)] w
      change ev PresentedGrp.of ((a,b)::w) = _ at step
      rw [step, ih]
      cases b <;> simp only [ev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, if_true, Bool.true_eq_false, if_false, Bool.false_eq_true] <;> rfl
  rw [toQuot, toQuot]
  exact Quot.sound (PresRel.rel h)

theorem hom_ext {α K : Type*} [Group K] {R : GenWord α → GenWord α → Prop}
    {f g : PresentedGrp α R →* K} (h : ∀ a, f (PresentedGrp.of a) = g (PresentedGrp.of a)) :
    f = g := by
  ext x
  induction x using Quot.inductionOn with
  | _ w =>
    induction w with
    | nil => change f 1 = g 1; simp
    | cons p w ih =>
      obtain ⟨a,b⟩ := p
      let q : PresentedGrp α R := Quot.mk (PresRel R) w
      have hq : f q = g q := ih
      cases b
      · change f ((PresentedGrp.of (R := R) a)⁻¹ * q) =
          g ((PresentedGrp.of (R := R) a)⁻¹ * q)
        simp [h, hq]
      · change f (PresentedGrp.of (R := R) a * q) = g (PresentedGrp.of (R := R) a * q)
        simp [h, hq]

def diagF (n : Nat) (forget : Bool) : Fin (n-1) ⊕ Fin (n-1) → SymmGroup n :=
  Sum.elim (fun i => if forget then 1 else symmGen i) symmGen

theorem diagRel (n : Nat) (forget : Bool) {u v} (h : VBRel n u v) :
    ev (diagF n forget) u = ev (diagF n forget) v := by
  have farR {i j} (h : far i j) : symmGen (n := n) i * symmGen j = symmGen j * symmGen i := by
    simpa [ev, symmGen] using rel_eq (SymmRel.of_braid (BraidRel.far_comm h) : SymmRel n _ _)
  have adjR {i j} (h : adj i j) : symmGen (n := n) i * (symmGen j * symmGen i) =
      symmGen j * (symmGen i * symmGen j) := by
    simpa [ev, symmGen] using rel_eq (SymmRel.of_braid (BraidRel.braid h) : SymmRel n _ _)
  have invR (i) : symmGen (n := n) i * symmGen i = 1 := by
    simpa [ev, symmGen] using rel_eq (SymmRel.invol (n := n) i)
  cases h with
  | mixed h => cases h <;> cases forget <;> simp [ev, diagF, invR] <;>
      first | (apply farR; assumption) | (apply adjR; assumption)
  | _ => cases forget <;> simp [ev, diagF, invR] <;>
      first | (apply farR; assumption) | (apply adjR; assumption)

def tau (i : Nat) : Equiv.Perm (Nat × Int) :=
  Equiv.prodCongr (Equiv.swap i (i+1)) (Equiv.refl Int)

theorem tau_sq (i : Nat) (p : Nat × Int) : tau i (tau i p) = p := by
  apply Prod.ext
  · change Equiv.swap i (i+1) (Equiv.swap i (i+1) p.1) = p.1
    exact (Equiv.swap i (i+1)).symm_apply_apply p.1
  · rfl

def sig (i : Nat) : Equiv.Perm (Nat × Int) where
  toFun p := ((tau i p).1, p.2 + if p.1 = i+1 then 1 else 0)
  invFun p := ((tau i p).1, p.2 - if (tau i p).1 = i+1 then 1 else 0)
  left_inv p := by
    apply Prod.ext
    · change (tau i (tau i p)).1 = p.1
      exact congrArg Prod.fst (tau_sq i p)
    · change p.2 + (if p.1 = i+1 then 1 else 0) -
        (if (tau i (tau i p)).1 = i+1 then 1 else 0) = p.2
      rw [tau_sq, add_sub_cancel_right]
  right_inv p := by
    apply Prod.ext
    · change (tau i (tau i p)).1 = p.1
      exact congrArg Prod.fst (tau_sq i p)
    · change p.2 - (if (tau i p).1 = i+1 then 1 else 0) +
        (if (tau i p).1 = i+1 then 1 else 0) = p.2
      exact sub_add_cancel _ _

theorem tau_apply (i : Nat) (p : Nat × Int) :
    tau i p = (Equiv.swap i (i+1) p.1, p.2) := rfl

theorem sig_apply (i : Nat) (p : Nat × Int) :
    sig i p = (Equiv.swap i (i+1) p.1, p.2 + if p.1 = i+1 then 1 else 0) := rfl

set_option maxHeartbeats 2000000 in
theorem modelRel (n : Nat) {u v} (h : VBRel n u v) :
    ev (Sum.elim (fun i : Fin (n-1) => sig i.val) (fun i => tau i.val)) u =
    ev (Sum.elim (fun i : Fin (n-1) => sig i.val) (fun i => tau i.val)) v := by
  cases h with
  | virt_invol i =>
    apply Equiv.ext
    intro p
    simpa [ev, Equiv.Perm.mul_apply] using tau_sq i.val p
  | mixed h =>
    cases h with
    | @mixed_far i j h =>
      unfold far at h
      apply Equiv.ext
      intro ⟨k,z⟩
      by_cases h₀ : k = i.val <;> by_cases h₁ : k = i.val+1 <;>
        by_cases h₂ : k = j.val <;> by_cases h₃ : k = j.val+1 <;>
        try omega
      all_goals simp (disch := omega) [if_pos, if_neg, ev, Equiv.Perm.mul_apply, sig_apply, tau_apply,
        Equiv.swap_apply_def, h₀, h₁, h₂, h₃]
    | @mixed_braid i j h =>
      unfold adj at h
      apply Equiv.ext
      intro ⟨k,z⟩
      by_cases h₀ : k = i.val <;> by_cases h₁ : k = i.val+1 <;>
        by_cases h₂ : k = j.val <;> by_cases h₃ : k = j.val+1 <;> rcases h with h|h <;>
        try omega
      all_goals simp (disch := omega) [if_pos, if_neg, ev, Equiv.Perm.mul_apply, sig_apply, tau_apply,
        Equiv.swap_apply_def, h₀, h₁, h₂, h₃, ← h]
  | @real_far i j h | @virt_far i j h =>
    unfold far at h
    apply Equiv.ext
    intro ⟨k,z⟩
    by_cases h₀ : k = i.val <;> by_cases h₁ : k = i.val+1 <;>
      by_cases h₂ : k = j.val <;> by_cases h₃ : k = j.val+1 <;>
      try omega
    all_goals simp (disch := omega) [if_pos, if_neg, ev, Equiv.Perm.mul_apply, sig_apply, tau_apply,
      Equiv.swap_apply_def, h₀, h₁, h₂, h₃]
  | @real_braid i j h | @virt_braid i j h =>
    unfold adj at h
    apply Equiv.ext
    intro ⟨k,z⟩
    by_cases h₀ : k = i.val <;> by_cases h₁ : k = i.val+1 <;>
      by_cases h₂ : k = j.val <;> by_cases h₃ : k = j.val+1 <;> rcases h with h|h <;>
      try omega
    all_goals simp (disch := omega) [if_pos, if_neg, ev, Equiv.Perm.mul_apply, sig_apply, tau_apply,
      Equiv.swap_apply_def, h₀, h₁, h₂, h₃, ← h]

end OMA.P_mo_348223

open OMA.P_mo_348223

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_348223.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ π
    open Monoid.Coprod in
    refine ⟨Monoid.Coprod G H, inferInstance, inl, inr,
      Monoid.Coprod.lift π (.id H), Monoid.Coprod.lift 1 (.id H),
      inl_injective, inr_injective, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (intro x; simp)
    intro W _ f g
    refine ⟨Monoid.Coprod.lift f g, ⟨fun x => by simp, fun x => by simp⟩, ?_⟩
    intro k hk
    apply Monoid.Coprod.hom_ext <;> ext x
    · simpa using hk.1 x
    · simpa using hk.2 x
  · intro n
    let b : BraidGroup n →* VirtualBraidGroup n := lift vbSigma fun h => by
      cases h with
      | far_comm h => simpa [ev, vbSigma] using rel_eq (VBRel.real_far h : VBRel n _ _)
      | braid h => simpa [ev, vbSigma] using rel_eq (VBRel.real_braid h : VBRel n _ _)
    let s : SymmGroup n →* VirtualBraidGroup n := lift vbTau fun h => by
      cases h with
      | invol i => simpa [ev, vbTau] using rel_eq (VBRel.virt_invol (n := n) i)
      | of_braid h =>
        cases h with
        | far_comm h => simpa [ev, vbTau] using rel_eq (VBRel.virt_far h : VBRel n _ _)
        | braid h => simpa [ev, vbTau] using rel_eq (VBRel.virt_braid h : VBRel n _ _)
    let d := lift (diagF n false) (diagRel n false)
    let f := lift (diagF n true) (diagRel n true)
    have sec : ∀ x, f (s x) = x := DFunLike.congr_fun
      (hom_ext (f := f.comp s) (g := MonoidHom.id _) (fun i => by
        simp only [MonoidHom.comp_apply, f, s, vbTau, lift_of, MonoidHom.id_apply]; rfl))
    refine ⟨b, s, d, f, ?_, ?_, ?_, ?_, ?_, ?_, Function.LeftInverse.injective sec,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [b, braidGen]
    · simp [s, symmGen]
    · intro i; simp only [d, vbSigma, lift_of]; rfl
    · intro i; simp only [d, vbTau, lift_of]; rfl
    · intro i; simp only [f, vbSigma, lift_of]; rfl
    · intro i
      simp only [f, vbTau, lift_of]
      rfl
    · intro hn
      let r : VirtualBraidGroup n →* BraidGroup n := lift (Sum.elim braidGen (fun _ => 1)) fun h => by
        cases h with
        | real_far h => simpa [ev, braidGen] using rel_eq (BraidRel.far_comm h : BraidRel n _ _)
        | real_braid h => simpa [ev, braidGen] using rel_eq (BraidRel.braid h : BraidRel n _ _)
        | mixed h =>
          cases h with
          | @mixed_far i j h => obtain ⟨i,hi⟩ := i; obtain ⟨j,hj⟩ := j; unfold far at h; omega
          | @mixed_braid i j h => obtain ⟨i,hi⟩ := i; obtain ⟨j,hj⟩ := j; unfold adj at h; omega
        | _ => simp [ev]
      apply Function.LeftInverse.injective (g := r)
      exact DFunLike.congr_fun (hom_ext (f := r.comp b) (g := MonoidHom.id _) (fun i => by
        simp [b, r, vbSigma, braidGen]))
    · intro x
      refine ⟨(x * (s (f x))⁻¹, f x), ⟨by simp [sec], by simp⟩, ?_⟩
      rintro ⟨y,z⟩ ⟨hy,hx⟩
      change x = y * s z at hx
      change f y = 1 at hy
      have hz : f x = z := by rw [hx]; simp [hy, sec]
      subst z
      rw [hx]
      simp [hy, sec]
    · intro u v h; cases h <;> rfl
    · intro u v h; cases h <;> rfl
    · intro i h
      let m := lift _ (modelRel n)
      have h' := congrArg (fun x => (m x) (i.val, 0)) h
      simp only [m, map_mul, vbSigma, vbTau, lift_of, Sum.elim_inl, Sum.elim_inr,
        Equiv.Perm.mul_apply] at h'
      simp (disch := omega) [sig_apply, tau_apply, Equiv.swap_apply_def] at h'
  · intro n hn
    have rels (forget : Bool) {u v} (h : ForbiddenVBRel n u v) :
        ev (diagF n forget) u = ev (diagF n forget) v := by
      cases h with
      | of_vb h => exact diagRel n forget h
      | forbidden h =>
        cases forget
        · simpa [ev, diagF, symmGen] using
            rel_eq (SymmRel.of_braid (BraidRel.braid (i := ⟨0, by omega⟩)
              (j := ⟨1, by omega⟩) (Or.inl rfl)) : SymmRel n _ _)
        · simp [ev, diagF]
    refine ⟨⟨lift _ (rels false), lift _ (rels true), ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i; simp only [fvbSigma, lift_of]; rfl
    · intro i; simp only [fvbTau, lift_of]; rfl
    · intro i; simp only [fvbSigma, lift_of]; rfl
    · intro i; simp only [fvbTau, lift_of]; rfl
    · let i0 : Fin (n-1) := ⟨0, by omega⟩
      let i1 : Fin (n-1) := ⟨1, by omega⟩
      change vbSigma i0 * vbTau i1 * vbSigma i0 ≠ vbTau i1 * vbSigma i0 * vbSigma i1
      intro h
      let m := lift _ (modelRel n)
      have h' := congrArg (fun x => (m x) (2, 0)) h
      simp only [m, map_mul, vbSigma, vbTau, lift_of, Sum.elim_inl, Sum.elim_inr,
        Equiv.Perm.mul_apply] at h'
      simp [i0, i1, sig_apply, tau_apply, Equiv.swap_apply_def] at h'
