import OMAStatements.S_mo_234577
import Mathlib

-- Problem: mo-234577
-- Upstream: https://mathoverflow.net/questions/234577
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_234577
open OMA.S_mo_234577


def actHom (M : C2ChainComplex) (q : ℤ) : M.obj q →+ M.obj q where
  toFun := M.act q
  map_zero' := M.act_zero q
  map_add' := M.act_add q

def dHom (M : C2ChainComplex) (q : ℤ) : M.obj (q+1) →+ M.obj q where
  toFun := M.d q
  map_zero' := M.d_zero q
  map_add' := M.d_add q

theorem w_zero (M : C2ChainComplex) (p q : ℤ) : tateW M p q 0 = 0 := by
  unfold tateW
  have h : M.act q (0 : M.obj q) = 0 := M.act_zero q
  rw [h]
  split <;> simp

theorem diff_transport (M : C2ChainComplex) (n : ℤ) (f : TateProd M n)
    (p q : ℤ) (h : n - 1 - p = q) :
    (h ▸ tateDiff M n f p : M.obj q) =
      tateW M (p+1) q ((show n - (p+1) = q by omega) ▸ f (p+1)) +
        if p % 2 = 0 then M.d q ((show n-p = q+1 by omega) ▸ f p)
        else -M.d q ((show n-p = q+1 by omega) ▸ f p) := by
  subst q
  rfl

theorem diff_sq_core (M : C2ChainComplex) (p q : ℤ)
    (x : M.obj q) (y : M.obj (q+1)) (z : M.obj (q+1+1)) :
    tateW M (p+1) q
      (tateW M (p+1+1) q x + if (p+1)%2=0 then M.d q y else -M.d q y) +
    (if p%2=0 then M.d q (tateW M (p+1) (q+1) y +
      if p%2=0 then M.d (q+1) z else -M.d (q+1) z)
    else -M.d q (tateW M (p+1) (q+1) y +
      if p%2=0 then M.d (q+1) z else -M.d (q+1) z)) = 0 := by
  have h1 : (p+1+1)%2 = p%2 := by omega
  by_cases h : p%2=0
  · have h' : (p+1)%2 ≠ 0 := by omega
    simp only [tateW, h1, h, h', if_true, if_false]
    have ha : ∀ a b : M.obj q, M.act q (a+b) = M.act q a + M.act q b := M.act_add q
    have han : ∀ a : M.obj q, M.act q (-a) = -M.act q a := (actHom M q).map_neg
    have hd : ∀ a b : M.obj (q+1), M.d q (a+b) = M.d q a + M.d q b := M.d_add q
    have hdn : ∀ a : M.obj (q+1), M.d q (-a) = -M.d q a := (dHom M q).map_neg
    have hdd : M.d q (M.d (q+1) z) = 0 := M.d_comp_d q z
    simp only [sub_eq_add_neg, ha, han, hd, hdn, M.act_inv, M.d_equiv, hdd]
    abel
  · have h' : (p+1)%2 = 0 := by omega
    simp only [tateW, h1, h, h', if_true, if_false]
    have ha : ∀ a b : M.obj q, M.act q (a+b) = M.act q a + M.act q b := M.act_add q
    have han : ∀ a : M.obj q, M.act q (-a) = -M.act q a := (actHom M q).map_neg
    have hd : ∀ a b : M.obj (q+1), M.d q (a+b) = M.d q a + M.d q b := M.d_add q
    have hdn : ∀ a : M.obj (q+1), M.d q (-a) = -M.d q a := (dHom M q).map_neg
    have hdd : M.d q (M.d (q+1) z) = 0 := M.d_comp_d q z
    simp only [sub_eq_add_neg, ha, han, hd, hdn, M.act_inv, M.d_equiv, hdd]
    abel

theorem diff_sq (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ) :
    tateDiff M (n-1) (tateDiff M n f) p = 0 := by
  let q := n-1-1-p
  have h := diff_transport M (n-1) (tateDiff M n f) p q rfl
  change tateDiff M (n-1) (tateDiff M n f) p = _ at h
  rw [h]
  rw [diff_transport M n f (p+1) q (by dsimp [q]; omega),
    diff_transport M n f p (q+1) (by dsimp [q]; omega)]
  exact diff_sq_core M p q _ _ _


theorem transport_zero (M : C2ChainComplex) {a b : ℤ} (h : a=b) :
    (h ▸ (0 : M.obj a) : M.obj b) = 0 := by
  subst b
  rfl

theorem diff_zero (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ)
    (h0 : f p = 0) (h1 : f (p+1) = 0) : tateDiff M n f p = 0 := by
  have h := diff_transport M n f p (n-1-p) rfl
  change tateDiff M n f p = _ at h
  rw [h, h0, h1, transport_zero, transport_zero, w_zero]
  have hd : M.d (n-1-p) 0 = 0 := M.d_zero _
  rw [hd]
  split <;> simp

theorem f2_transport {a b : ℤ} (h : a=b) (x : W_F2.obj a) :
    ((h ▸ x : W_F2.obj b) : ZMod 2 × ZMod 2) = x := by
  subst b
  rfl

theorem f2_diff (n : ℤ) (f : TateProd W_F2 n) (p : ℤ) :
    (tateDiff W_F2 n f p : ZMod 2 × ZMod 2) =
      (0, (f p : ZMod 2 × ZMod 2).1 + (f (p+1) : ZMod 2 × ZMod 2).1) := by
  have h := diff_transport W_F2 n f p (n-1-p) rfl
  change tateDiff W_F2 n f p = _ at h
  rw [h, f2_transport, f2_transport]
  generalize hf : f p = u
  generalize hg : f (p+1) = v
  change ZMod 2 × ZMod 2 at u v
  change (tateW W_F2 (p+1) (n-1-p) v +
    (if p%2=0 then W_F2.d (n-1-p) u else -W_F2.d (n-1-p) u) : ZMod 2 × ZMod 2) =
    (0, u.1 + v.1)
  have hv : ∀ (x : ZMod 2 × ZMod 2),
      x + (x.1, x.1+x.2) = (0,x.1) ∧ x - (x.1,x.1+x.2) = (0,x.1) := by decide
  have hu : ∀ a b : ZMod 2,
      ((0,b) + (0,a) : ZMod 2 × ZMod 2) = (0,a+b) ∧
      ((0,b) + -(0,a) : ZMod 2 × ZMod 2) = (0,a+b) := by decide
  unfold tateW
  change ((if (p+1)%2=0 then v + (v.1,v.1+v.2) else v - (v.1,v.1+v.2)) +
      (if p%2=0 then (0,u.1) else -(0,u.1)) : ZMod 2 × ZMod 2) = _
  rw [(hv v).1, (hv v).2]
  split_ifs <;> first | exact (hu u.1 v.1).1 | exact (hu u.1 v.1).2


theorem zero_upper (a : ℤ → ZMod 2) (N k : ℤ)
    (hN : ∀ p > N, a p = 0) (hr : ∀ p ≥ k, a p + a (p+1) = 0)
    (p : ℤ) (hp : k ≤ p) : a p = 0 := by
  let b := max (N+1) k
  have hb : N < b := by dsimp [b]; omega
  refine Int.inductionOn' (motive := fun p => k ≤ p → a p = 0) p b ?_ ?_ ?_ hp
  · intro _
    exact hN b hb
  · intro i hi _ _
    exact hN (i+1) (by omega)
  · intro i _ ih hi
    have h := hr (i-1) hi
    rw [show i-1+1=i by omega, ih (by omega), add_zero] at h
    exact h

theorem zero_lower (a : ℤ → ZMod 2) (A k : ℤ)
    (hA : ∀ p < A, a p = 0) (hr : ∀ p < k, a p + a (p+1) = 0)
    (p : ℤ) (hp : p ≤ k) : a p = 0 := by
  let b := min (A-1) k
  have hb : b < A := by dsimp [b]; omega
  refine Int.inductionOn' (motive := fun p => p ≤ k → a p = 0) p b ?_ ?_ ?_ hp
  · intro _
    exact hA b hb
  · intro i _ ih hi
    have h := hr i (by omega)
    rw [ih (by omega), zero_add] at h
    exact h
  · intro i hi _ _
    exact hA (i-1) (by omega)

theorem bounded_support (M : C2ChainComplex) (n : ℤ) (hM : IsBounded M)
    (f : TateProd M n) : ∃ A B : ℤ, ∀ p : ℤ, p < A ∨ B < p → f p = 0 := by
  obtain ⟨A,B,h⟩ := hM
  refine ⟨n-B,n-A,?_⟩
  intro p hp
  exact h (n-p) (by omega) (f p)

theorem bounded_bij (M : C2ChainComplex) (n : ℤ) (hM : IsBounded M) :
    Function.Bijective (tateOplusToHalf M n) ∧ Function.Bijective (tateHalfToProd M n) := by
  constructor
  · constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun x : TateHalf M n => x.1) h)
    · intro f
      exact ⟨⟨f.1, bounded_support M n hM f.1⟩, Subtype.ext rfl⟩
  · constructor
    · intro a b h
      exact Subtype.ext h
    · intro f
      obtain ⟨A,B,h⟩ := bounded_support M n hM f
      exact ⟨⟨f,B,fun p hp => h p (Or.inr hp)⟩, rfl⟩

theorem f2_acyclic : IsAcyclic W_F2 := by
  intro q x hx
  change ZMod 2 × ZMod 2 at x
  change ((0,x.1) : ZMod 2 × ZMod 2) = (0,0) at hx
  have h : x.1 = 0 := congrArg Prod.snd hx
  refine ⟨(x.2,0),?_⟩
  change ((0,x.2) : ZMod 2 × ZMod 2) = x
  exact Prod.ext h.symm rfl


theorem f2_oplus (n : ℤ) :
    ∃ g : TateOplus W_F2 (n-1),
      (∀ p : ℤ, tateDiff W_F2 (n-1) g.1 p = 0) ∧
      (∀ f : TateOplus W_F2 n, tateDiff W_F2 n f.1 ≠ g.1) := by
  let g : TateProd W_F2 (n-1) := fun p => (0, if p=0 then 1 else 0)
  have hs : ∃ A B : ℤ, ∀ p : ℤ, p < A ∨ B < p → g p = 0 := by
    refine ⟨0,0,?_⟩
    intro p hp
    change ((0, if p=0 then 1 else 0) : ZMod 2 × ZMod 2) = (0,0)
    rw [if_neg (by omega)]
  refine ⟨⟨g,hs⟩,?_ ,?_⟩
  · intro p
    rw [f2_diff]
    change ((0, (0 : ZMod 2) + 0) : ZMod 2 × ZMod 2) = (0,0)
    rw [zero_add]
  · intro f he
    let a : ℤ → ZMod 2 := fun p => (f.1 p : ZMod 2 × ZMod 2).1
    have hr : ∀ p : ℤ, a p + a (p+1) = if p=0 then 1 else 0 := by
      intro p
      have h := congrArg (fun h : TateProd W_F2 (n-1) =>
        (h p : ZMod 2 × ZMod 2).2) he
      change (tateDiff W_F2 n f.1 p : ZMod 2 × ZMod 2).2 = _ at h
      rw [f2_diff] at h
      exact h
    obtain ⟨A,B,hf⟩ := f.2
    have hlow : ∀ p < A, a p = 0 := by
      intro p hp
      exact congrArg (fun x : W_F2.obj (n-p) => (x : ZMod 2 × ZMod 2).1)
        (hf p (Or.inl hp))
    have hupp : ∀ p > B, a p = 0 := by
      intro p hp
      exact congrArg (fun x : W_F2.obj (n-p) => (x : ZMod 2 × ZMod 2).1)
        (hf p (Or.inr hp))
    have h0 : a 0 = 0 := zero_lower a A 0 hlow
      (fun p hp => by rw [hr, if_neg (by omega)]) 0 le_rfl
    have h1 : a 1 = 0 := zero_upper a B 1 hupp
      (fun p hp => by rw [hr, if_neg (by omega)]) 1 le_rfl
    have hh := hr 0
    simp only [zero_add, h0, show (0 : ℤ)+1=1 by decide, h1] at hh
    exact (by decide : (0 : ZMod 2) ≠ 1) hh

theorem f2_prod (n : ℤ) :
    ∃ g : TateProd W_F2 (n-1),
      (∀ p : ℤ, tateDiff W_F2 (n-1) g p = 0) ∧
      (∀ f : TateProd W_F2 n, tateDiff W_F2 n f ≠ g) := by
  let g : TateProd W_F2 (n-1) := fun _ => (1,0)
  refine ⟨g,?_,?_⟩
  · intro p
    rw [f2_diff]
    change ((0, (1 : ZMod 2) + 1) : ZMod 2 × ZMod 2) = (0,0)
    decide
  · intro f he
    have h := congrArg (fun h : TateProd W_F2 (n-1) =>
      (h 0 : ZMod 2 × ZMod 2).1) he
    change (tateDiff W_F2 n f 0 : ZMod 2 × ZMod 2).1 = 1 at h
    rw [f2_diff] at h
    exact (by decide : (0 : ZMod 2) ≠ 1) h

theorem f2_half (n : ℤ) (g : TateHalf W_F2 (n-1))
    (hg : ∀ p : ℤ, tateDiff W_F2 (n-1) g.1 p = 0) :
    ∃ f : TateHalf W_F2 n, tateDiff W_F2 n f.1 = g.1 := by
  obtain ⟨N,hN⟩ := g.2
  let a : ℤ → ZMod 2 := fun p => (g.1 p : ZMod 2 × ZMod 2).1
  let b : ℤ → ZMod 2 := fun p => (g.1 p : ZMod 2 × ZMod 2).2
  have htail : ∀ p > N, a p = 0 := by
    intro p hp
    exact congrArg (fun x : W_F2.obj (n-1-p) => (x : ZMod 2 × ZMod 2).1) (hN p hp)
  have hbtail : ∀ p > N, b p = 0 := by
    intro p hp
    exact congrArg (fun x : W_F2.obj (n-1-p) => (x : ZMod 2 × ZMod 2).2) (hN p hp)
  have hrec : ∀ p : ℤ, a p + a (p+1) = 0 := by
    intro p
    have h := hg p
    rw [f2_diff] at h
    exact congrArg (fun x : W_F2.obj (n-1-1-p) => (x : ZMod 2 × ZMod 2).2) h
  have ha : ∀ p : ℤ, a p = 0 := fun p =>
    zero_upper a N p htail (fun q _ => hrec q) p le_rfl
  let c : ℤ → ZMod 2 := fun p => ∑ i ∈ Finset.Icc p N, b i
  have hc : ∀ p > N, c p = 0 := by
    intro p hp
    simp [c, Finset.Icc_eq_empty_of_lt hp]
  have hcb : ∀ p : ℤ, c p + c (p+1) = b p := by
    intro p
    by_cases hp : p ≤ N
    · have hh : c p = b p + c (p+1) := by
        dsimp [c]
        rw [← Finset.insert_Icc_add_one_left_eq_Icc hp, Finset.sum_insert]
        simp
      rw [hh, add_assoc]
      have hz : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [hz, add_zero]
    · rw [hc p (by omega), hc (p+1) (by omega), hbtail p (by omega), zero_add]
  let f : TateProd W_F2 n := fun p => (c p,0)
  have hf : ∃ N : ℤ, ∀ p : ℤ, N < p → f p = 0 := by
    refine ⟨N,?_⟩
    intro p hp
    change ((c p,0) : ZMod 2 × ZMod 2) = (0,0)
    rw [hc p hp]
  refine ⟨⟨f,hf⟩,?_⟩
  funext p
  rw [f2_diff]
  change ((0,c p + c (p+1)) : ZMod 2 × ZMod 2) = g.1 p
  rw [hcb]
  exact Prod.ext (ha p).symm rfl

end OMA.Aux_mo_234577

open OMA.S_mo_234577 OMA.Aux_mo_234577 in
theorem OMA.solution : type_of% @OMA.S_mo_234577.main := by
  refine ⟨?_,?_,f2_acyclic,?_,f2_half⟩
  · intro M n
    refine ⟨diff_sq M n,?_,?_⟩
    · intro f
      obtain ⟨N,hN⟩ := f.2
      refine ⟨N,?_⟩
      intro p hp
      exact diff_zero M n f.1 p (hN p hp) (hN (p+1) (by omega))
    · intro f
      obtain ⟨A,B,h⟩ := f.2
      refine ⟨A-1,B,?_⟩
      intro p hp
      exact diff_zero M n f.1 p (h p (by omega)) (h (p+1) (by omega))
  · intro M h n
    exact bounded_bij M n h
  · intro n
    exact ⟨f2_oplus n,f2_prod n⟩
