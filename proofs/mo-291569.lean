import OMAStatements.S_mo_291569

open scoped BigOperators
namespace BernoulliScore
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def w (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def bit (b : Bool) : ℝ := if b then 1 else 0
def sign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def mass (p : ℝ) (x : ι → Bool) : ℝ := ∏ i, w p (x i)
noncomputable def other (p : ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, w p (x j)

def flip (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i (!x i)
lemma flip_inv (i : ι) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases hj : j=i
  · subst j
    simp [flip]
  · simp [flip,hj]

lemma other_flip (p : ℝ) (i : ι) (x : ι → Bool) : other p i (flip i x) = other p i x := by
  unfold other
  apply Finset.prod_congr rfl
  intro j hj
  simp [flip,(Finset.mem_erase.mp hj).1]

lemma sign_flip (i : ι) (x : ι → Bool) : sign (flip i x i) = -sign (x i) := by
  cases hx : x i <;> simp [flip,sign,hx]

lemma mass_split (p : ℝ) (i : ι) (x : ι → Bool) : mass p x = other p i x * w p (x i) := by
  exact (Finset.prod_erase_mul Finset.univ (fun j => w p (x j)) (Finset.mem_univ i)).symm

lemma total_mass (p : ℝ) : (∑ x : ι → Bool, mass p x) = 1 := by
  have hb : (∑ b : Bool, w p b) = 1 := by
    simp [w]
  have h := (Fintype.prod_sum (fun (_ : ι) (b : Bool) => w p b)).symm
  simpa only [mass,hb,Finset.prod_const_one] using h

lemma cancel_sign (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ)
    (hg : ∀ x, g (flip i x)=g x) :
    (∑ x : ι → Bool, other p i x * sign (x i) * g x) = 0 := by
  let f : (ι → Bool) → ℝ := fun x => other p i x * sign (x i) * g x
  have hflip (x : ι → Bool) : f (flip i x) = -f x := by
    dsimp only [f]
    rw [other_flip,sign_flip,hg]
    ring
  have h := Equiv.sum_comp ((flip_inv i).toPerm (flip i)) f
  change (∑ x : ι → Bool, f (flip i x)) = ∑ x, f x at h
  simp_rw [hflip] at h
  rw [Finset.sum_neg_distrib] at h
  change (∑ x : ι → Bool, f x) = 0
  linarith

lemma mass_center (p : ℝ) (i : ι) (x : ι → Bool) :
    mass p x * (bit (x i)-p) = p*(1-p)*other p i x*sign (x i) := by
  rw [mass_split p i x]
  cases hx : x i <;> simp [w,bit,sign,hx] <;> ring

lemma cancel_center (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ)
    (hg : ∀ x, g (flip i x)=g x) :
    (∑ x : ι → Bool, mass p x * (bit (x i)-p) * g x) = 0 := by
  calc
    _ = p*(1-p)*(∑ x : ι → Bool, other p i x*sign (x i)*g x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mass_center]
      ring
    _ = 0 := by rw [cancel_sign p i g hg];ring

lemma marginal (p : ℝ) (i : ι) : (∑ x : ι → Bool, mass p x*bit (x i)) = p := by
  have h := cancel_center p i (fun _ => 1) (fun _ => rfl)
  simp only [mul_one,mul_sub,Finset.sum_sub_distrib] at h
  rw [←Finset.sum_mul,total_mass,one_mul] at h
  linarith

lemma centered_square (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ)
    (hg : ∀ x, g (flip i x)=g x) :
    (∑ x : ι → Bool, mass p x*(bit (x i)-p)^2*g x) =
      p*(1-p)*(∑ x : ι → Bool, mass p x*g x) := by
  calc
    _ = (1-2*p)*(∑ x : ι → Bool, mass p x*(bit (x i)-p)*g x) +
        p*(1-p)*(∑ x : ι → Bool, mass p x*g x) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases hx : x i <;> simp [bit,hx] <;> ring
    _ = _ := by rw [cancel_center p i g hg];ring

lemma mass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) : 0 ≤ mass p x := by
  unfold mass
  apply Finset.prod_nonneg
  intro i _
  cases hx : x i <;> simp [w,hx] <;> linarith

noncomputable def E (p : ℝ) (g : (ι → Bool) → ℝ) : ℝ := ∑ x, mass p x*g x
lemma E_one (p : ℝ) : E (ι:=ι) p (fun _ => 1)=1 := by simp only [E,mul_one,total_mass]
lemma E_add (p : ℝ) (g h : (ι → Bool) → ℝ) : E p (fun x => g x+h x)=E p g+E p h := by
  simp only [E,mul_add,Finset.sum_add_distrib]
lemma E_sub (p : ℝ) (g h : (ι → Bool) → ℝ) : E p (fun x => g x-h x)=E p g-E p h := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]
lemma E_const_mul (p c : ℝ) (g : (ι → Bool) → ℝ) : E p (fun x => c*g x)=c*E p g := by
  unfold E
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma E_const (p c : ℝ) : E (ι:=ι) p (fun _ => c)=c := by
  have h := E_const_mul (ι:=ι) p c (fun _ => 1)
  simpa only [mul_one,E_one] using h
lemma E_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (g : (ι → Bool) → ℝ)
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ E p g := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (mass_nonneg p hp hp1 x) (hg x)
lemma E_mono (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (g h : (ι → Bool) → ℝ)
    (hgh : ∀ x, g x ≤ h x) : E p g ≤ E p h := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hgh x) (mass_nonneg p hp hp1 x)
lemma E_center (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ) (hg : ∀ x, g (flip i x)=g x) :
    E p (fun x => (bit (x i)-p)*g x)=0 := by
  simpa only [E,mul_assoc] using cancel_center p i g hg
lemma E_center_sq (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ) (hg : ∀ x, g (flip i x)=g x) :
    E p (fun x => (bit (x i)-p)^2*g x)=p*(1-p)*E p g := by
  simpa only [E,mul_assoc] using centered_square p i g hg
lemma E_cross_center (p : ℝ) (i j : ι) (hij : i ≠ j) (g : (ι → Bool) → ℝ)
    (hg : ∀ x, g (flip i x)=g x) :
    E p (fun x => (bit (x i)-p)*(bit (x j)-p)*g x)=0 := by
  have h := E_center p i (fun x => (bit (x j)-p)*g x) (by
    intro x
    rw [hg x]
    simp [flip,Ne.symm hij])
  simpa only [mul_assoc] using h
lemma E_abs_sq_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (g : (ι → Bool) → ℝ) :
    (E p (fun x => |g x|))^2 ≤ E p (fun x => (g x)^2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (ι → Bool))
    (r:=fun x => mass p x* |g x|) (f:=mass p) (g:=fun x => mass p x*(g x)^2)
    (fun x _ => mass_nonneg p hp hp1 x)
    (fun x _ => mul_nonneg (mass_nonneg p hp hp1 x) (sq_nonneg (g x)))
    (fun x _ => le_of_eq (by simp only [mul_pow,sq_abs];ring))
  simpa only [E,total_mass,one_mul] using h
lemma E_abs_le_of_sq (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (g : (ι → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hvar : E p (fun x => (g x)^2) ≤ C^2) :
    E p (fun x => |g x|) ≤ C := by
  have h := (E_abs_sq_le p hp hp1 g).trans hvar
  have h0 := E_nonneg p hp hp1 (fun x => |g x|) (fun x => abs_nonneg _)
  nlinarith

lemma E_congr (p : ℝ) (g h : (ι → Bool) → ℝ) (hgh : ∀ x, g x=h x) : E p g=E p h := by
  unfold E
  apply Finset.sum_congr rfl
  intro x _
  rw [hgh x]
lemma E_sum {κ : Type*} (p : ℝ) (s : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    E p (fun x => ∑ i ∈ s, f i x)=∑ i ∈ s, E p (f i) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
lemma variance_sum {κ : Type*} [DecidableEq κ] (p : ℝ) (s : Finset κ)
    (f : κ → (ι → Bool) → ℝ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E p (fun x => f i x*f j x)=0) :
    E p (fun x => (∑ i ∈ s, f i x)^2)=∑ i ∈ s, E p (fun x => (f i x)^2) := by
  have hs : E p (fun x => (∑ i ∈ s, f i x)^2)=
      E p (fun x => ∑ i ∈ s, ∑ j ∈ s, f i x*f j x) := by
    apply E_congr
    intro x
    rw [pow_two,Finset.sum_mul_sum]
  rw [hs,E_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [E_sum]
  calc
    (∑ j ∈ s, E p (fun x => f i x*f j x)) = E p (fun x => f i x*f i x) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        exact hcross i hi j hj (Ne.symm hji)
      · intro hni
        exact (hni hi).elim
    _ = _ := by simp only [pow_two]
lemma projection_center (p : ℝ) (i : ι) (A g : (ι → Bool) → ℝ)
    (hA : ∀ x, A (flip i x)=A x) (h01 : ∀ x, A x=0 ∨ A x=1)
    (hg : ∀ x, A x=0 → g (flip i x)=g x) :
    E p (fun x => (bit (x i)-p)*g x)=E p (fun x => (bit (x i)-p)*A x*g x) := by
  have hf : ∀ x, (1-A (flip i x))*g (flip i x)=(1-A x)*g x := by
    intro x
    rw [hA x]
    rcases h01 x with h0 | h1
    · rw [hg x h0]
    · simp only [h1,sub_self,zero_mul]
  have hz := E_center p i (fun x => (1-A x)*g x) hf
  have he : E p (fun x => (bit (x i)-p)*g x)=
      E p (fun x => (bit (x i)-p)*A x*g x)+
      E p (fun x => (bit (x i)-p)*((1-A x)*g x)) := by
    rw [←E_add]
    apply E_congr
    intro x
    ring
  rw [hz,add_zero] at he
  exact he
lemma active_center_sq (p : ℝ) (i : ι) (A : (ι → Bool) → ℝ)
    (hA : ∀ x, A (flip i x)=A x) (h01 : ∀ x, A x=0 ∨ A x=1) :
    E p (fun x => (A x*(bit (x i)-p))^2)=p*(1-p)*E p A := by
  calc
    _ = E p (fun x => (bit (x i)-p)^2*A x) := by
      apply E_congr
      intro x
      rcases h01 x with h | h <;> simp [h]
    _ = _ := E_center_sq p i A hA
lemma active_cross_center (p : ℝ) (i j : ι) (hij : i ≠ j)
    (A B : (ι → Bool) → ℝ)
    (hA : ∀ x, A (flip i x)=A x) (hB : ∀ x, B (flip i x)=B x) :
    E p (fun x => (A x*(bit (x i)-p))*(B x*(bit (x j)-p)))=0 := by
  calc
    _ = E p (fun x => (bit (x i)-p)*(bit (x j)-p)*(A x*B x)) := by
      apply E_congr
      intro x
      ring
    _ = 0 := E_cross_center p i j hij (fun x => A x*B x) (by intro x;rw [hA x,hB x])
end BernoulliScore

namespace BernoulliPath
open BernoulliScore
variable {n : ℕ}
noncomputable def left (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if h : 0  <  i.val then bit (x ⟨i.val-1,by omega⟩) else 0
noncomputable def right (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if h : i.val + 1  <  n then bit (x ⟨i.val+1,h⟩) else 0
noncomputable def active (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if left i x+right i x=0 then 0 else 1
lemma bit_01 (b : Bool) : bit b=0 ∨ bit b=1 := by cases b <;> simp [bit]
lemma left_01 (i : Fin n) (x : Fin n → Bool) : left i x=0 ∨ left i x=1 := by
  unfold left
  split_ifs
  · exact bit_01 _
  · exact Or.inl rfl
lemma right_01 (i : Fin n) (x : Fin n → Bool) : right i x=0 ∨ right i x=1 := by
  unfold right
  split_ifs
  · exact bit_01 _
  · exact Or.inl rfl
lemma active_01 (i : Fin n) (x : Fin n → Bool) : active i x=0 ∨ active i x=1 := by
  unfold active
  split_ifs <;> simp
lemma active_le (i : Fin n) (x : Fin n → Bool) : active i x ≤ left i x+right i x := by
  rcases left_01 i x with hl | hl <;> rcases right_01 i x with hr | hr <;>
    norm_num [active,hl,hr]
lemma left_flip (i j : Fin n) (hpar : i.val%2=j.val%2) (x : Fin n → Bool) :
    left i (BernoulliScore.flip j x)=left i x := by
  unfold left
  split_ifs with hi
  · have hne : (⟨i.val-1,by omega⟩ : Fin n) ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      dsimp at hv
      omega
    simp only [BernoulliScore.flip,Function.update_of_ne hne]
  · rfl
lemma right_flip (i j : Fin n) (hpar : i.val%2=j.val%2) (x : Fin n → Bool) :
    right i (BernoulliScore.flip j x)=right i x := by
  unfold right
  split_ifs with hi
  · have hne : (⟨i.val+1,hi⟩ : Fin n) ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      dsimp at hv
      omega
    simp only [BernoulliScore.flip,Function.update_of_ne hne]
  · rfl
lemma active_flip (i j : Fin n) (hpar : i.val%2=j.val%2) (x : Fin n → Bool) :
    active i (BernoulliScore.flip j x)=active i x := by
  simp only [active,left_flip i j hpar x,right_flip i j hpar x]
lemma E_left_le (p : ℝ) (hp : 0≤p) (i : Fin n) : E p (left i) ≤ p := by
  change E p (fun x => left i x) ≤ p
  by_cases hi : 0  <  i.val
  · simpa only [E,left,dif_pos hi] using le_of_eq (marginal p (⟨i.val-1,by omega⟩ : Fin n))
  · simpa only [left,dif_neg hi,E_const] using hp
lemma E_right_le (p : ℝ) (hp : 0≤p) (i : Fin n) : E p (right i) ≤ p := by
  change E p (fun x => right i x) ≤ p
  by_cases hi : i.val + 1  <  n
  · simpa only [E,right,dif_pos hi] using le_of_eq (marginal p (⟨i.val+1,hi⟩ : Fin n))
  · simpa only [right,dif_neg hi,E_const] using hp
lemma E_active_le (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (i : Fin n) : E p (active i) ≤ 2*p := by
  have h := E_mono p hp hp1 (active i) (fun x => left i x+right i x) (active_le i)
  rw [E_add] at h
  have hl := E_left_le p hp i
  have hr := E_right_le p hp i
  linarith
lemma inactive_neighbor (i j : Fin n) (x : Fin n → Bool) (ha : active i x=0)
    (hadj : i.val+1=j.val ∨ j.val+1=i.val) : x j=false := by
  have hsum : left i x+right i x=0 := by
    by_contra h
    have hz : (1:ℝ)=0 := by simpa only [active,if_neg h] using ha
    norm_num at hz
  have hl0 : left i x=0 := by
    rcases left_01 i x with h | h <;> rcases right_01 i x with h' | h' <;> linarith
  have hr0 : right i x=0 := by
    rcases left_01 i x with h | h <;> rcases right_01 i x with h' | h' <;> linarith
  have hb : bit (x j)=0 := by
    rcases hadj with hj | hj
    · have ht : i.val + 1  <  n := by omega
      have he : (⟨i.val+1,ht⟩ : Fin n)=j := Fin.ext hj
      simpa only [right,dif_pos ht,he] using hr0
    · have ht : 0  <  i.val := by omega
      have he : (⟨i.val-1,by omega⟩ : Fin n)=j := by
        apply Fin.ext
        change i.val-1=j.val
        omega
      simpa only [left,dif_pos ht,he] using hl0
  cases hj : x j <;> simp [bit,hj] at hb ⊢

def edge (x : Fin n → Bool) (i : Fin n) : ℕ :=
  if h : i.val + 1  <  n then if x i && x ⟨i.val+1,h⟩ then 1 else 0 else 0
def pairCount (x : Fin n → Bool) : ℕ := ∑ i, edge x i
lemma pairCount_le (x : Fin n → Bool) : pairCount x ≤ n := by
  have h : ∀ i : Fin n, edge x i ≤ 1 := by
    intro i
    unfold edge
    split_ifs <;> omega
  simpa only [pairCount,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    using Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h i)
lemma pairCount_inactive_flip (i : Fin n) (x : Fin n → Bool) (ha : active i x=0) :
    pairCount (BernoulliScore.flip i x)=pairCount x := by
  unfold pairCount
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : j.val+1 < n
  · let k : Fin n := ⟨j.val+1,ht⟩
    have hkval : k.val=j.val+1 := rfl
    by_cases hji : j=i
    · subst j
      have hkfalse := inactive_neighbor i k x ha (Or.inl hkval.symm)
      have hki : k≠i := by intro he;have hv:=congrArg Fin.val he;dsimp [k] at hv;omega
      simp only [edge,dif_pos ht]
      change (if BernoulliScore.flip i x i && BernoulliScore.flip i x k then 1 else 0)=(if x i && x k then 1 else 0)
      simp only [BernoulliScore.flip,Function.update_of_ne hki,hkfalse,Bool.and_false,if_false]
    · by_cases hki : k=i
      · have hjfalse := inactive_neighbor i j x ha (Or.inr (by have hv:=congrArg Fin.val hki;dsimp [k] at hv;omega))
        simp [edge,ht,BernoulliScore.flip,Function.update_of_ne hji,hjfalse]
      · simp only [edge,dif_pos ht]
        change (if BernoulliScore.flip i x j && BernoulliScore.flip i x k then 1 else 0)=(if x j && x k then 1 else 0)
        simp only [BernoulliScore.flip,Function.update_of_ne hji,Function.update_of_ne hki]
  · simp only [edge,dif_neg ht]
end BernoulliPath
namespace BernoulliScore
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def dE (p : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, (∑ i, other p i x*sign (x i))*g x
lemma w_hasDeriv (p : ℝ) (b : Bool) : HasDerivAt (fun r => w r b) (sign b) p := by
  cases b
  · convert! (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p) using 1 <;> simp [w,sign]
  · convert! hasDerivAt_id p using 1 <;> simp [w,sign]
lemma mass_hasDeriv (p : ℝ) (x : ι → Bool) :
    HasDerivAt (fun r => mass r x) (∑ i,other p i x*sign (x i)) p := by
  simpa only [mass,other,smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => w_hasDeriv p (x i)))
lemma E_hasDeriv (p : ℝ) (g : (ι → Bool) → ℝ) :
    HasDerivAt (fun r => E r g) (dE p g) p := by
  simpa only [E,dE] using
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => (mass_hasDeriv p x).mul_const (g x)))
lemma other_score (p : ℝ) (hp : p≠0) (hp1 : 1-p≠0) (i : ι) (x : ι → Bool) :
    other p i x*sign (x i)=mass p x*(bit (x i)-p)/(p*(1-p)) := by
  apply (eq_div_iff (mul_ne_zero hp hp1)).2
  rw [mass_center]
  ring
lemma dE_score (p : ℝ) (hp : p≠0) (hp1 : 1-p≠0) (g : (ι → Bool) → ℝ) :
    dE p g=(∑ i, E p (fun x => (bit (x i)-p)*g x))/(p*(1-p)) := by
  calc
    dE p g = ∑ i, ∑ x : ι → Bool, other p i x*sign (x i)*g x := by
      unfold dE
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ i, E p (fun x => (bit (x i)-p)*g x)/(p*(1-p)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [E,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [other_score p hp hp1 i x]
      ring
    _ = _ := (Finset.sum_div _ _ _).symm
lemma E_abs_bound (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (g : (ι → Bool) → ℝ) :
    |E p g| ≤ E p (fun x => |g x|) := by
  calc
    _ ≤ ∑ x : ι → Bool, |mass p x*g x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      unfold E
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul,abs_of_nonneg (mass_nonneg p hp hp1 x)]
lemma E_abs_mul_le (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (T g : (ι → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) : |E p (fun x => T x*g x)| ≤ E p (fun x => |T x|) := by
  calc
    _ ≤ E p (fun x => |T x*g x|) := E_abs_bound p hp hp1 _
    _ ≤ _ := E_mono p hp hp1 _ _ (by
      intro x
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg x) (abs_nonneg (T x)))
end BernoulliScore

namespace BernoulliPath
open BernoulliScore
variable {n : ℕ}
def colors (c : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val%2=c)
noncomputable def score (c : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ colors c, active i x*(bit (x i)-p)
noncomputable def scaled (c : ℕ) (p theta : ℝ) (x : Fin n → Bool) : ℝ :=
  (-2*theta)/(p*(1-p))*score c p x
lemma score_split (p : ℝ) (x : Fin n → Bool) :
    (∑ i, active i x*(bit (x i)-p))=score 0 p x+score 1 p x := by
  unfold score colors
  simp only [Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hm : i.val % 2  <  2 := Nat.mod_lt _ (by decide)
  by_cases he : i.val%2=0
  · simp only [he,zero_ne_one,if_true,if_false,add_zero]
  · have ho : i.val%2=1 := by omega
    simp only [he,ho,one_ne_zero,if_true,if_false,zero_add]
lemma score_variance (p : ℝ) (c : ℕ) :
    E p (fun x : Fin n → Bool => (score c p x)^2)=
      ∑ i ∈ colors (n:=n) c, p*(1-p)*E p (active i) := by
  unfold score
  rw [variance_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact active_center_sq p i (active i) (active_flip i i rfl) (active_01 i)
  · intro i hi j hj hij
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    exact active_cross_center p i j hij (active i) (active j)
      (active_flip i i rfl) (active_flip j i (hj'.trans hi'.symm))
lemma score_variance_bound (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (c : ℕ) :
    E p (fun x : Fin n → Bool => (score c p x)^2) ≤ 2*(n:ℝ)*p^2*(1-p) := by
  rw [score_variance]
  have hfac : 0≤p*(1-p) := mul_nonneg hp (sub_nonneg.2 hp1)
  have hconst : 0≤p*(1-p)*(2*p) := mul_nonneg hfac (by positivity)
  have hcard : (colors (n:=n) c).card≤n := by
    simpa only [colors,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (s:=Finset.univ) (p:=fun i : Fin n => i.val%2=c))
  calc
    _ ≤ ∑ i ∈ colors (n:=n) c, p*(1-p)*(2*p) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (E_active_le p hp hp1 i) hfac
    _ = ((colors (n:=n) c).card:ℝ)*(p*(1-p)*(2*p)) := by simp
    _ ≤ (n:ℝ)*(p*(1-p)*(2*p)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hconst
    _ = _ := by ring
lemma scaled_abs_bound (theta : ℝ) (ht0 : 0 < theta) (ht1 : theta < 1) (c : ℕ) :
    E (1-theta^2) (fun x : Fin n → Bool => |scaled c (1-theta^2) theta x|) ≤
      4*Real.sqrt (n:ℝ) := by
  let p : ℝ := 1-theta^2
  have hp : 0 < p := by dsimp [p];nlinarith
  have hp1 : p < 1 := by dsimp [p];nlinarith
  have hrel : theta^2=1-p := by dsimp [p];ring
  have hpne := ne_of_gt hp
  have hdne : 1-p≠0 := ne_of_gt (sub_pos.2 hp1)
  have hnn : (0:ℝ)≤n := Nat.cast_nonneg _
  apply E_abs_le_of_sq p (le_of_lt hp) (le_of_lt hp1) _ _ (by positivity)
  have hvar := score_variance_bound (n:=n) p (le_of_lt hp) (le_of_lt hp1) c
  calc
    E p (fun x : Fin n → Bool => (scaled c p theta x)^2) =
        ((-2*theta)/(p*(1-p)))^2*E p (fun x : Fin n → Bool => (score c p x)^2) := by
      simp only [scaled,mul_pow,E_const_mul]
    _ ≤ ((-2*theta)/(p*(1-p)))^2*(2*(n:ℝ)*p^2*(1-p)) :=
      mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    _ = 8*(n:ℝ)*(theta^2/(1-p)) := by
      field_simp [hpne,hdne]
      <;> ring
    _ = 8*(n:ℝ) := by rw [hrel,div_self hdne,mul_one]
    _ ≤ (4*Real.sqrt (n:ℝ))^2 := by rw [mul_pow,Real.sq_sqrt hnn];nlinarith
end BernoulliPath

namespace BernoulliPath
open BernoulliScore
variable {n : ℕ}
lemma dE_active (p : ℝ) (hp : p≠0) (hp1 : 1-p≠0) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ i x, active i x=0 → g (BernoulliScore.flip i x)=g x) :
    dE p g=E p (fun x => (score 0 p x+score 1 p x)*g x)/(p*(1-p)) := by
  rw [dE_score p hp hp1]
  congr 1
  calc
    (∑ i, E p (fun x => (bit (x i)-p)*g x)) =
        ∑ i, E p (fun x => (active i x*(bit (x i)-p))*g x) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = E p (fun x => (bit (x i)-p)*active i x*g x) :=
          projection_center p i (active i) g (active_flip i i rfl) (active_01 i) (hg i)
        _ = _ := E_congr p _ _ (by intro x;ring)
    _ = E p (fun x => (∑ i, active i x*(bit (x i)-p))*g x) := by
      rw [←E_sum]
      apply E_congr
      intro x
      rw [Finset.sum_mul]
    _ = _ := E_congr p _ _ (by intro x;rw [score_split])
lemma param_hasDeriv (theta : ℝ) (g : (Fin n → Bool) → ℝ) :
    HasDerivAt (fun t => E (1-t^2) g) (dE (1-theta^2) g*(-2*theta)) theta := by
  have ht : HasDerivAt (fun t : ℝ => 1-t^2) (-2*theta) theta := by
    convert! (hasDerivAt_const theta (1:ℝ)).sub ((hasDerivAt_id theta).pow 2) using 1 <;> dsimp only [id] <;> ring
  exact (E_hasDeriv (1-theta^2) g).comp theta ht
lemma param_deriv_bound (theta : ℝ) (ht0 : 0 < theta) (ht1 : theta < 1)
    (g : (Fin n → Bool) → ℝ) (hg1 : ∀ x, |g x| ≤ 1)
    (hg : ∀ i x, active i x=0 → g (BernoulliScore.flip i x)=g x) :
    |dE (1-theta^2) g*(-2*theta)| ≤ 8*Real.sqrt (n:ℝ) := by
  let p : ℝ := 1-theta^2
  have hp : 0 < p := by dsimp [p];nlinarith
  have hp1 : p < 1 := by dsimp [p];nlinarith
  have he : dE p g*(-2*theta)=
      E p (fun x => scaled 0 p theta x*g x)+E p (fun x => scaled 1 p theta x*g x) := by
    rw [dE_active p (ne_of_gt hp) (ne_of_gt (sub_pos.2 hp1)) g hg]
    calc
      E p (fun x => (score 0 p x+score 1 p x)*g x)/(p*(1-p))*(-2*theta) =
          (-2*theta)/(p*(1-p))*E p (fun x => (score 0 p x+score 1 p x)*g x) := by ring
      _ = _ := by
        rw [←E_const_mul,←E_add]
        exact E_congr p _ _ (by intro x;unfold scaled;ring)
  change |dE p g*(-2*theta)| ≤ _
  rw [he]
  calc
    _ ≤ |E p (fun x => scaled 0 p theta x*g x)| + |E p (fun x => scaled 1 p theta x*g x)| := abs_add_le _ _
    _ ≤ E p (fun x => |scaled 0 p theta x|)+E p (fun x => |scaled 1 p theta x|) :=
      add_le_add (E_abs_mul_le p (le_of_lt hp) (le_of_lt hp1) _ g hg1)
        (E_abs_mul_le p (le_of_lt hp) (le_of_lt hp1) _ g hg1)
    _ ≤ 4*Real.sqrt (n:ℝ)+4*Real.sqrt (n:ℝ) :=
      add_le_add (scaled_abs_bound theta ht0 ht1 0) (scaled_abs_bound theta ht0 ht1 1)
    _ = _ := by ring
end BernoulliPath

lemma bounded_deriv_lipschitz (f df : ℝ → ℝ) (C : ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hbound : ∀ t, 0 < t → t < 1 → |df t| ≤ C)
    (a b : ℝ) (ha : a∈Set.Icc 0 1) (hb : b∈Set.Icc 0 1) :
    |f a-f b| ≤ C* |a-b| := by
  have hordered : ∀ u v : ℝ, 0≤u → u < v → v≤1 → |f u-f v| ≤ C* |u-v| := by
    intro u v hu huv hv
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f df huv
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have hdc := hbound c (lt_of_le_of_lt hu hc.1) (lt_of_lt_of_le hc.2 hv)
    have hdiff : f v-f u=df c*(v-u) := ((eq_div_iff (sub_ne_zero.2 huv.ne')).1 he).symm
    calc
      |f u-f v|=|f v-f u| := abs_sub_comm _ _
      _ = |df c| * |v-u| := by rw [hdiff,abs_mul]
      _ ≤ C* |v-u| := mul_le_mul_of_nonneg_right hdc (abs_nonneg _)
      _ = _ := by rw [abs_sub_comm v u]
  rcases lt_trichotomy a b with hab | heq | hba
  · exact hordered a b ha.1 hab hb.2
  · simp only [heq,sub_self,abs_zero,mul_zero,le_refl]
  · calc
      _ = |f b-f a| := abs_sub_comm _ _
      _ ≤ C* |b-a| := hordered b a hb.1 hba ha.2
      _ = _ := by rw [abs_sub_comm b a]

namespace BernoulliPath
open BernoulliScore
variable {n : ℕ}
noncomputable def cmass (p : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if pairCount x=k then mass p x else 0
lemma binning (p : ℝ) (phi : ℕ → ℝ) :
    E p (fun x : Fin n → Bool => phi (pairCount x))=
      ∑ k ∈ Finset.range (n+1), phi k*cmass (n:=n) p k := by
  calc
    _ = ∑ x : Fin n → Bool, ∑ k ∈ Finset.range (n+1),
        if pairCount x=k then mass p x*phi k else 0 := by
      unfold E
      apply Finset.sum_congr rfl
      intro x _
      have hk : pairCount x ∈ Finset.range (n+1) := Finset.mem_range.2 (by have := pairCount_le x;omega)
      symm
      calc
        _ = (if pairCount x=pairCount x then mass p x*phi (pairCount x) else 0) := by
          apply Finset.sum_eq_single
          · intro j _ hji
            exact if_neg (Ne.symm hji)
          · intro hnot
            exact (hnot hk).elim
        _ = _ := if_pos rfl
    _ = ∑ k ∈ Finset.range (n+1), ∑ x : Fin n → Bool,
        if pairCount x=k then mass p x*phi k else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      unfold cmass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : pairCount x=k <;> simp only [hx,if_true,if_false,mul_zero] <;> ring

theorem whole (n : ℕ) (p q : ℝ) (hp : p∈Set.Ico 0 1) (hq : q∈Set.Icc 0 1) :
    (∑ k ∈ Finset.range (n+1), |cmass (n:=n) p k-cmass (n:=n) q k|)/2 ≤
      4*Real.sqrt ((n:ℝ)/(1-p))* |p-q| := by
  let phi : ℕ → ℝ := fun k => if cmass (n:=n) p k-cmass (n:=n) q k < 0 then -1 else 1
  let g : (Fin n → Bool) → ℝ := fun x => phi (pairCount x)
  have hphi : ∀ k, |phi k| ≤ 1 := by
    intro k
    dsimp [phi]
    split_ifs <;> norm_num
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => hphi (pairCount x)
  have hginv : ∀ i x, active i x=0 → g (BernoulliScore.flip i x)=g x := by
    intro i x hx
    dsimp only [g]
    rw [pairCount_inactive_flip i x hx]
  have hsum : E p g-E q g=∑ k ∈ Finset.range (n+1), |cmass (n:=n) p k-cmass (n:=n) q k| := by
    dsimp only [g]
    rw [binning,binning,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [←mul_sub]
    dsimp only [phi]
    by_cases hk : cmass (n:=n) p k-cmass (n:=n) q k < 0
    · rw [if_pos hk,abs_of_neg hk]
      ring
    · rw [if_neg hk,abs_of_nonneg (le_of_not_gt hk),one_mul]
  let a := Real.sqrt (1-p)
  let b := Real.sqrt (1-q)
  have ha0 : 0 < a := Real.sqrt_pos.2 (sub_pos.2 hp.2)
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have ha1 : a≤1 := Real.sqrt_le_one.2 (by linarith [hp.1])
  have hb1 : b≤1 := Real.sqrt_le_one.2 (by linarith [hq.1])
  have ha2 : a^2=1-p := Real.sq_sqrt (by linarith [hp.2])
  have hb2 : b^2=1-q := Real.sq_sqrt (by linarith [hq.2])
  have hepa : 1-a^2=p := by rw [ha2];ring
  have heqb : 1-b^2=q := by rw [hb2];ring
  have hm := bounded_deriv_lipschitz
    (fun t : ℝ => E (1-t^2) g) (fun t => dE (1-t^2) g*(-2*t)) (8*Real.sqrt (n:ℝ))
    (fun t => param_hasDeriv t g)
    (fun t ht0 ht1 => param_deriv_bound t ht0 ht1 g hg1 hginv)
    a b ⟨le_of_lt ha0,ha1⟩ ⟨hb0,hb1⟩
  rw [hepa,heqb,hsum] at hm
  have habprod : (a-b)*(a+b)=q-p := by nlinarith [ha2,hb2]
  have hratio : |a-b| ≤ |p-q| / a := by
    apply (le_div_iff₀ ha0).2
    calc
      |a-b| * a ≤ |a-b| * (a+b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |p-q| := by
        rw [←abs_of_nonneg (add_nonneg (le_of_lt ha0) hb0),←abs_mul,habprod,abs_sub_comm]
  have hsumle := (le_abs_self (∑ k ∈ Finset.range (n+1), |cmass (n:=n) p k-cmass (n:=n) q k|)).trans hm
  calc
    _ ≤ 4*Real.sqrt (n:ℝ)* |a-b| := by linarith
    _ ≤ 4*Real.sqrt (n:ℝ)*(|p-q| / a) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      dsimp only [a]
      ring
end BernoulliPath


theorem OMA.solution : type_of% @OMA.S_mo_291569.main := by
  intro n p q hp hq
  exact BernoulliPath.whole n p q hp hq
