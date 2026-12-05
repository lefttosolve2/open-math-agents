import OMAStatements.S_mo_90923
import Mathlib
open OMA.S_mo_90923
namespace OMA.M90923
variable {G : Type*} [Group G] {S : Set G} {m : ℕ}
private theorem splitW {n} {x y : G × Multiplicative (ZMod m)} (h : Walk (axes S m) n x y) : ∃ k p q : ℕ, Walk S k x.1 y.1 ∧ n = k+p+q ∧ y.2.toAdd = x.2.toAdd + p - q := by
  induction h with
  | nil => exact ⟨0,0,0,.nil _,by omega,by simp⟩
  | @step n x y w s hs ih =>
    obtain ⟨k,p,q,hk,hn,he⟩ := ih
    rcases hs with ⟨hs,hs'⟩ | ⟨hs, hp | hp⟩
    · exact ⟨k+1,p,q,.step hk hs,by omega,by simpa [Prod.snd_mul, hs'] using he⟩
    · refine ⟨k,p+1,q,by simpa [hs] using hk,by omega,?_⟩
      change y.2.toAdd + s.2.toAdd = _
      rw [hp,he]; simp; ring
    · refine ⟨k,p,q+1,by simpa [hs] using hk,by omega,?_⟩
      change y.2.toAdd + s.2.toAdd = _
      rw [hp,he]; simp; ring
private theorem liftW {k a b} (h : Walk S k a b) (c : Multiplicative (ZMod m)) : Walk (axes S m) k (a,c) (b,c) := by
  induction h with
  | nil => exact .nil _
  | @step n x y w s hs ih => simpa using (Walk.step ih (s := (s,1)) (Or.inl ⟨hs,rfl⟩ : (s,1) ∈ axes S m))
private theorem vert {k x b} {c : Multiplicative (ZMod m)} (h : Walk (axes S m) k x (b,c)) (z : ZMod m) (hz : z = 1 ∨ z = -1) (t : ℕ) : Walk (axes S m) (k+t) x (b,Multiplicative.ofAdd (c.toAdd + t*z)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have hs : (1,Multiplicative.ofAdd z) ∈ axes S m := by
      apply Or.inr
      refine ⟨rfl, ?_⟩
      rcases hz with hz | hz
      · exact Or.inl (by simp [hz])
      · exact Or.inr (by simp [hz])
    have hh := Walk.step ih hs
    simpa [Nat.succ_eq_add_one, add_mul, Prod.mul_def, mul_assoc, add_assoc] using hh
end OMA.M90923
open OMA.M90923
theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  intro G _ _ S symm gen m _ x r
  classical
  let d (b : G) := Nat.find (gen x.1 b)
  have shapes (u : Sphere (axes S m) x r) : u.val.2.toAdd = x.2.toAdd + ((r-d u.val.1 : ℕ) : ZMod m) ∨ u.val.2.toAdd = x.2.toAdd - ((r-d u.val.1 : ℕ) : ZMod m) := by
    obtain ⟨k,p,q,hk,hn,he⟩ := splitW u.property.1
    have hd : d u.val.1 ≤ k := Nat.find_min' _ hk
    have base := liftW (Nat.find_spec (gen x.1 u.val.1)) x.2
    have aux (t : ℕ) (z : ZMod m) (hz : z = 1 ∨ z = -1) (heq : u.val.2.toAdd = x.2.toAdd + t*z) : r ≤ d u.val.1 + t := by
      by_contra! hh
      apply u.property.2 _ hh
      convert vert base z hz t using 1
      exact Prod.ext rfl (congrArg Multiplicative.ofAdd heq)
    by_cases h : q ≤ p
    · have heq : u.val.2.toAdd = x.2.toAdd + ((p-q : ℕ) : ZMod m)*1 := by rw [Nat.cast_sub h,he]; ring
      have hh := aux _ _ (Or.inl rfl) heq
      have eq : r-d u.val.1 = p-q := by omega
      left; simpa [eq] using heq
    · have heq : u.val.2.toAdd = x.2.toAdd + ((q-p : ℕ) : ZMod m)*(-1) := by rw [Nat.cast_sub (by omega : p ≤ q),he]; ring
      have hh := aux _ _ (Or.inr rfl) heq
      have eq : r-d u.val.1 = q-p := by omega
      right; simpa [eq,sub_eq_add_neg] using heq
  let f (u : Sphere (axes S m) x r) : G × Bool := (u.val.1,decide (u.val.2.toAdd = x.2.toAdd + ((r-d u.val.1 : ℕ) : ZMod m)))
  have inj : Function.Injective f := by
    intro u v huv
    have h₁ : (f u).1 = (f v).1 := congrArg (fun p : G × Bool => p.1) huv
    change u.val.1 = v.val.1 at h₁
    have h₂ := congrArg (fun p : G × Bool => p.2) huv
    dsimp [f] at h₂
    rw [h₁] at h₂
    apply Subtype.ext; apply Prod.ext h₁; apply Multiplicative.toAdd.injective
    rcases shapes u with h|h <;> rcases shapes v with j|j <;> rw [h₁] at h <;> simp_all
  simpa [Nat.card_prod,Nat.card_eq_fintype_card,mul_comm] using Nat.card_le_card_of_injective f inj
