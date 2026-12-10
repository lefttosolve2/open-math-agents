import OMAStatements.S_mo_275557
import Mathlib.Tactic

open OMA.S_mo_275557

namespace OMA.P_mo_275557

lemma pointwise (C : ClosureSpace) (f : ClosureAut C) :
    InKerChi C f ↔ ∀ a, C.cl (fun y => y = a) (f.fn a) ∧ C.cl (fun y => y = a) (f.inv a) := by
  constructor
  · intro h a
    have ha := C.extensive (fun y => y = a) a rfl
    have hh := h (C.cl (fun y => y = a)) (C.idempotent _) 
    exact ⟨(hh a).mpr ha, (hh (f.inv a)).mp (by rw [f.right_inv]; exact ha)⟩
  · intro h S hs x
    have aux : ∀ a, S a → S (f.fn a) ∧ S (f.inv a) := by
      intro a ha
      have hm : ∀ y, y = a → S y := fun y hy => hy.symm ▸ ha
      exact ⟨hs _ (C.monotone _ _ hm _ (h a).1), hs _ (C.monotone _ _ hm _ (h a).2)⟩
    exact ⟨fun hx => by simpa only [f.left_inv] using (aux (f.fn x) hx).2, fun hx => (aux x hx).1⟩

lemma conjugate (C : ClosureSpace) (f g : ClosureAut C) (hf : InKerChi C f) :
    InKerChi C (ClosureAut.comp g (ClosureAut.comp f (ClosureAut.symm g))) := by
  intro S hs x
  let P := fun y => S (g.fn y)
  have hp : img g.fn P = S := by
    funext y
    apply propext
    exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz, fun hy => ⟨g.inv y, by simpa [P,g.right_inv], g.right_inv y⟩⟩
  have hc : IsClosed C P := by
    intro y hy
    apply hs
    rw [← hp]
    exact (g.pres_cl P (g.fn y)).mpr ⟨y,hy,rfl⟩
  change S (g.fn (f.fn (g.inv x))) ↔ S x
  have hh := hf P hc (g.inv x)
  simpa only [P, g.right_inv] using hh

variable (K : FieldData)

lemma subcancel (a b : K.Carrier) :
    K.add (K.mul (K.neg K.one) a) (K.add a b) = b := by
  have hk := K.right_distrib (K.neg K.one) K.one a
  rw [K.neg_add,K.zero_mul,K.one_mul] at hk
  rw [← K.add_assoc,← hk,K.zero_add]
  
lemma nondeg : IsNonDegenerate (vecSpanCl K) := by
  intro X Y h ⟨x,hx,hnx⟩ y hy
  change K.Carrier × K.Carrier at x y
  change VecSpan K X y
  let z := (K.add x.1 y.1, K.add x.2 y.2)
  have hu : VecSpan K (fun t => X t ∨ Y t) z :=
    VecSpan.add ((vecSpanCl K).monotone _ _ (fun _ h => Or.inl h) _ hx)
      ((vecSpanCl K).monotone _ _ (fun _ h => Or.inr h) _ hy)
  rcases (h z).mp hu with hz | hz
  · have hh := VecSpan.add (VecSpan.smul (K.neg K.one) hx) hz
    simpa only [z, subcancel] using hh
  · exfalso
    apply hnx
    change VecSpan K Y x
    have hh := VecSpan.add (VecSpan.smul (K.neg K.one) hy) hz
    have hxy : z = (K.add y.1 x.1, K.add y.2 x.2) := by simp only [z, K.add_comm]
    rw [hxy] at hh
    simpa only [subcancel] using hh

lemma single {a v : K.Carrier × K.Carrier} (h : VecSpan K (fun y => y = a) v) :
    ∃ c, v = (K.mul c a.1, K.mul c a.2) := by
  induction h with
  | zero => exact ⟨K.zero, by simp only [K.zero_mul]⟩
  | mem ha => exact ⟨K.one, by simp only [K.one_mul, ha]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨c,rfl⟩ := ih1
    obtain ⟨d,rfl⟩ := ih2
    exact ⟨K.add c d, by simp only [K.right_distrib]⟩
  | smul c _ ih =>
    obtain ⟨d,rfl⟩ := ih
    exact ⟨K.mul c d, by simp only [K.mul_assoc]⟩

lemma diagonal (T : LinAut K) (c : K.Carrier)
    (h1 : T.fn (K.one,K.zero) = (c,K.zero)) (h2 : T.fn (K.zero,K.one) = (K.zero,c)) :
    c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1,K.mul c v.2) := by
  constructor
  · intro hc
    have he := congrArg T.inv (h1.trans (by rw [hc, ← T.map_zero]))
    exact K.one_ne_zero (congrArg Prod.fst (by simpa only [T.left_inv] using he))
  · rintro ⟨a,b⟩
    have ha := T.map_smul a (K.one,K.zero)
    have hb := T.map_smul b (K.zero,K.one)
    simp only [K.mul_one,K.mul_zero,h1,h2] at ha hb
    have hh := T.map_add (a,K.zero) (K.zero,b)
    simpa only [K.add_zero,K.zero_add,ha,hb,K.mul_zero,K.mul_comm a c,K.mul_comm b c] using hh

lemma kernel_scalar (T : LinAut K) (h : InKerChi (vecSpanCl K) (linAutToClosureAut K T)) :
    ∃ c, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1,K.mul c v.2) := by
  have p := (pointwise _ _).mp h
  obtain ⟨c,hc⟩ := single K (p (K.one,K.zero)).1
  obtain ⟨d,hd⟩ := single K (p (K.zero,K.one)).1
  obtain ⟨e,he⟩ := single K (p (K.one,K.one)).1
  change T.fn _ = _ at hc hd he
  simp only [K.mul_one,K.mul_zero] at hc hd he
  have hh := T.map_add (K.one,K.zero) (K.zero,K.one)
  simp only [K.add_zero,K.zero_add,hc,hd,he] at hh
  have hcd : c = d := (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
  exact ⟨c, diagonal K T c hc (hcd.symm ▸ hd)⟩

lemma scalar_kernel (T : LinAut K) (c : K.Carrier)
    (hc : c ≠ K.zero) (h : ∀ v, T.fn v = (K.mul c v.1,K.mul c v.2)) :
    InKerChi (vecSpanCl K) (linAutToClosureAut K T) := by
  intro S hs v
  change K.Carrier × K.Carrier at v
  change S (T.fn v) ↔ S v
  constructor
  · intro hv
    apply hs
    change VecSpan K S v
    have hh := VecSpan.smul (K.inv c) (VecSpan.mem hv)
    have hi : K.mul (K.inv c) c = K.one := (K.mul_comm _ _).trans (K.mul_inv_cancel c hc)
    rw [h v] at hh
    simpa only [← K.mul_assoc, hi, K.one_mul] using hh
  · intro hv
    apply hs
    change VecSpan K S (T.fn v)
    rw [h]
    exact VecSpan.smul c (VecSpan.mem hv)

def swap : LinAut K where
  fn v := (v.2,v.1)
  inv v := (v.2,v.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

def shear : LinAut K where
  fn v := (K.add v.1 v.2,v.2)
  inv v := (K.add (K.mul (K.neg K.one) v.2) v.1,v.2)
  left_inv v := by
    apply Prod.ext
    · change K.add (K.mul (K.neg K.one) v.2) (K.add v.1 v.2) = v.1
      rw [K.add_comm v.1 v.2, subcancel]
    · rfl
  right_inv v := by
    apply Prod.ext
    · change K.add (K.add (K.mul (K.neg K.one) v.2) v.1) v.2 = v.1
      rw [K.add_assoc,K.add_comm v.1 v.2,subcancel]
    · rfl
  map_zero := by simp only [K.zero_add]
  map_add u v := by
    apply Prod.ext
    · change K.add (K.add u.1 v.1) (K.add u.2 v.2) = K.add (K.add u.1 u.2) (K.add v.1 v.2)
      rw [K.add_assoc,K.add_assoc,← K.add_assoc v.1,K.add_comm v.1 u.2,K.add_assoc]
    · rfl
  map_smul c v := by simp only [K.left_distrib]

lemma center_scalar (T : LinAut K)
    (h : ∀ (G : LinAut K) v, T.fn (G.fn v) = G.fn (T.fn v)) :
    ∃ c, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1,K.mul c v.2) := by
  let v := (K.one,K.zero)
  have hh := h (shear K) v
  have hs : (shear K).fn v = v := by simp [shear,v,K.add_zero]
  rw [hs] at hh
  have he : (T.fn v).1 = K.add (T.fn v).1 (T.fn v).2 := congrArg Prod.fst hh
  have hb := congrArg (K.add (K.mul (K.neg K.one) (T.fn v).1)) he
  rw [subcancel] at hb
  have hz := subcancel K (T.fn v).1 K.zero
  rw [K.add_zero] at hz
  have hc : (T.fn v).2 = K.zero := hb.symm.trans hz
  have h1 : T.fn v = ((T.fn v).1,K.zero) := Prod.ext rfl hc
  have h2 := h (swap K) v
  change T.fn (K.zero,K.one) = _ at h2
  rw [h1] at h2
  exact ⟨(T.fn v).1, diagonal K T _ h1 h2⟩

lemma scalar_center (T : LinAut K) (c : K.Carrier)
    (h : ∀ v, T.fn v = (K.mul c v.1,K.mul c v.2)) (G : LinAut K) (v : K.Carrier × K.Carrier) :
    T.fn (G.fn v) = G.fn (T.fn v) := by rw [h (G.fn v),h v,G.map_smul]

instance : DecidableEq fieldF3.Carrier := inferInstanceAs (DecidableEq (Fin 3))
instance : Fintype fieldF3.Carrier := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq blockSpace.Carrier := inferInstanceAs (DecidableEq (Fin 2 × Fin 2))

def twoF : fieldF3.Carrier := (2 : Fin 3)

def minusF : LinAut fieldF3 where
  fn v := (fieldF3.mul twoF v.1,fieldF3.mul twoF v.2)
  inv v := (fieldF3.mul twoF v.1,fieldF3.mul twoF v.2)
  left_inv := by decide
  right_inv := by decide
  map_zero := by decide
  map_add := by decide
  map_smul := by decide

def blockAut (f : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (hi : ∀ x, f (f x) = x) (hf : ∀ x y, (f x).1 = (f y).1 ↔ x.1 = y.1) :
    ClosureAut blockSpace where
  fn := f
  inv := f
  left_inv := hi
  right_inv := hi
  pres_cl S y := by
    change Fin 2 × Fin 2 at y
    change (∃ j, img f S (y.1,j)) ↔ img f (blockSpace.cl S) y
    constructor
    · rintro ⟨j,x,hx,he⟩
      refine ⟨f y,⟨x.2,?_⟩,hi y⟩
      have hxy : x.1 = (f y).1 := (hf x (f y)).mp (by rw [he,hi])
      simpa only [← hxy,Prod.eta] using hx
    · rintro ⟨x,⟨j,hj⟩,he⟩
      refine ⟨(f (x.1,j)).2,(x.1,j),hj,?_⟩
      apply Prod.ext
      · have hh : (f x).1 = y.1 := congrArg (fun p : Fin 2 × Fin 2 => p.1) he
        exact ((hf (x.1,j) x).mpr rfl).trans hh
      · rfl

def blockFlip (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (x.1,if x.1 = 0 then 1 - x.2 else x.2)

def swapBlocks (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (1-x.1,x.2)

def bflip : ClosureAut blockSpace := blockAut blockFlip (by decide) (by decide)
def bswap : ClosureAut blockSpace := blockAut swapBlocks (by decide) (by decide)

end OMA.P_mo_275557

open OMA.P_mo_275557

theorem OMA.solution : type_of% @OMA.S_mo_275557.main := by
  refine ⟨?_,?_,nondeg fieldF3,?_,?_,?_,?_⟩
  · intro C f g
    refine ⟨pointwise C f,fun _ _ _ => Iff.rfl,?_,?_,conjugate C f g⟩
    · intro hf hg S hs x
      exact (hg S hs (f.fn x)).trans (hf S hs x)
    · intro hf S hs x
      simpa only [ClosureAut.symm, f.right_inv] using (hf S hs (f.inv x)).symm
  · intro K
    refine ⟨nondeg K,fun T => ⟨⟨kernel_scalar K T,?_⟩,⟨?_,center_scalar K T⟩⟩⟩
    · rintro ⟨c,hc,h⟩
      exact scalar_kernel K T c hc h
    · rintro ⟨c,_,h⟩
      exact scalar_center K T c h
  · exact ⟨minusF,by decide,scalar_kernel fieldF3 minusF twoF (by decide) (fun _ => rfl),
      scalar_center fieldF3 minusF twoF (fun _ => rfl)⟩
  · intro h
    let X : blockSpace.Carrier → Prop := fun x => x.1 = 0
    let Y : blockSpace.Carrier → Prop := fun x => x.1 = 1
    have he : ∀ z, blockSpace.cl (fun t => X t ∨ Y t) z ↔ blockSpace.cl X z ∨ blockSpace.cl Y z := by
      intro z
      constructor
      · rintro ⟨j,hj|hj⟩
        · exact Or.inl ⟨j,hj⟩
        · exact Or.inr ⟨j,hj⟩
      · rintro (⟨j,hj⟩|⟨j,hj⟩)
        · exact ⟨j,Or.inl hj⟩
        · exact ⟨j,Or.inr hj⟩
    have hh := h X Y he ⟨(0,0),⟨0,rfl⟩,by rintro ⟨j,hj⟩; exact (by decide : (0 : Fin 2) ≠ 1) hj⟩ (1,0) ⟨0,rfl⟩
    obtain ⟨j,hj⟩ := hh
    exact (by decide : (1 : Fin 2) ≠ 0) hj
  · rintro x ⟨j,hj⟩
    exact hj
  · refine ⟨bflip,?_,?_,?_⟩
    · change blockFlip ((0,0) : Fin 2 × Fin 2) ≠ (0,0)
      decide
    · intro S hs x
      change Fin 2 × Fin 2 at x
      constructor
      · intro hx
        exact hs x ⟨(bflip.fn x).2,by simpa only [bflip,blockAut,blockFlip] using hx⟩
      · intro hx
        exact hs (bflip.fn x) ⟨x.2,by change S (x.1,x.2); exact hx⟩
    · intro h
      exact (by decide : bflip.fn (bswap.fn ((0,0) : Fin 2 × Fin 2)) ≠ bswap.fn (bflip.fn ((0,0) : Fin 2 × Fin 2))) (h bswap ((0,0) : Fin 2 × Fin 2))
