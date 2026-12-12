import OMAReductions.R_oeis_a343419_R3_H2_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a343419&since=2396972
-- Boundary localization uses #2397225. Reuses orderRanks and the gap
-- equivalences from our R3.H1 in https://github.com/lefttosolve2/open-math-agents/pull/266134
noncomputable section
open scoped Classical
namespace CountGap
open OMA.S_oeis_a343419

def Rise {n : ℕ} (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p i < p j
def Fall {n : ℕ} (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p j < p i

def T (A B : Finset ℕ) := ∀ i k l h : ℕ,
  i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A

def Good (n m b : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ x ∈ A, x ≤ n-1-m) ∧ (∀ x ∈ B, x ≤ n-1-b) ∧
  n-1-m ∈ A ∧ n-1-b ∈ B ∧ (0 ∈ A ∨ 0 ∈ B) ∧
  Disjoint A B ∧ T A B ∧ T B A ∧
  (∀ x ∈ A, ∀ y ∈ A, n-1 ≤ x+y → x+y-(n-1) ∈ A)

def Exact {n : ℕ} (p : Equiv.Perm (Fin n)) (A B : Finset ℕ) : Prop :=
  (∀ d : ℕ, 0 < d → d < n → (Rise p d ↔ n-1-d ∈ A)) ∧
  (∀ d : ℕ, 0 < d → d < n → (Fall p d ↔ n-1-d ∈ B))

variable {n m b : ℕ} {A B : Finset ℕ}

def tags (m b : ℕ) (D : Finset ℤ) : Prop :=
  m ≠ b ∧ (m : ℤ) ∉ D ∧ -(b : ℤ) ∉ D ∧
  (∀ d : ℕ, 0 < d → d < m → (d : ℤ) ∈ D) ∧
  (∀ d : ℕ, 0 < d → d < b → -(d : ℤ) ∈ D)

def allD (n : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (diffSet n)
def layer (n m b : ℕ) := (allD n).filter (tags m b)



private lemma noPos {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    (d : ℤ) ∉ diffSet n p.symm ↔ Rise p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p j,p i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = d at he
    have := h (p.symm y) (p.symm x) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this

private lemma noNeg {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    -(d : ℤ) ∉ diffSet n p.symm ↔ Fall p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p i,p j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = -(d : ℤ) at he
    have := h (p.symm x) (p.symm y) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this

def negD (D : Finset ℤ) := D.image (fun x => -x)

@[simp] private lemma negD_mem {D : Finset ℤ} {x : ℤ} :
    x ∈ negD D ↔ -x ∈ D := by
  simp [negD, neg_eq_iff_eq_neg]

private lemma symmImage {D : Finset ℤ} (h : D ∈ layer n m b) :
    negD D ∈ layer n b m := by
  obtain ⟨h, hn, hm, hb, u, v⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_,Ne.symm hn,by simpa using hb,by simpa using hm,
     fun d pos lt => by simpa using v d pos lt, fun d pos lt => by simpa using u d pos lt⟩
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨p.trans Fin.revPerm,Finset.mem_univ _,?_⟩
  unfold negD diffSet
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z hz
  simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev,Function.comp_apply]
  omega

private lemma symmLE : (layer n m b).card ≤ (layer n b m).card := by
  refine Finset.card_le_card_of_injOn negD (fun _ h => symmImage h) ?_
  intro D _ E _ h
  ext x
  have hx : -x ∈ negD D ↔ -x ∈ negD E := by rw [h]
  simpa using hx

theorem symmetry (n m b : ℕ) : (layer n m b).card = (layer n b m).card :=
  le_antisymm symmLE symmLE


def profiles (n m b : ℕ) :=
  let M := n-1-m
  let q := n-1-b
  let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
  let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
    i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
  I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
    Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
    (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)

private lemma mem_profiles :
    (A,B) ∈ profiles n m b ↔ Good n m b A B := by
  simp only [profiles,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,
    Finset.subset_iff,Finset.mem_range,Nat.lt_succ_iff,Good,T,and_assoc]

def enc (n : ℕ) (D : Finset ℤ) :=
  ((Finset.range (n-1)).filter (fun t => ((n-1-t : ℕ) : ℤ) ∉ D),
   (Finset.range (n-1)).filter (fun t => -((n-1-t : ℕ) : ℤ) ∉ D))

private lemma enc_pos {D : Finset ℤ} {d : ℕ} (hd : 0 < d) (hu : d < n) :
    n-1-d ∈ (enc n D).1 ↔ (d : ℤ) ∉ D := by
  simp only [enc,Finset.mem_filter,Finset.mem_range,show n-1-(n-1-d) = d by omega,
    and_iff_right (show n-1-d < n-1 by omega)]

private lemma enc_neg {D : Finset ℤ} {d : ℕ} (hd : 0 < d) (hu : d < n) :
    n-1-d ∈ (enc n D).2 ↔ -(d : ℤ) ∉ D := by
  simp only [enc,Finset.mem_filter,Finset.mem_range,show n-1-(n-1-d) = d by omega,
    and_iff_right (show n-1-d < n-1 by omega)]

private lemma exact_enc (p : Equiv.Perm (Fin n)) :
    Exact p (enc n (diffSet n p.symm)).1 (enc n (diffSet n p.symm)).2 :=
  ⟨fun _ hd hu => (noPos hd p).symm.trans (enc_pos hd hu).symm,
   fun _ hd hu => (noNeg hd p).symm.trans (enc_neg hd hu).symm⟩

private lemma all_bounds {D : Finset ℤ} (hd : D ∈ allD n) {x : ℤ}
    (hx : x ∈ D) : -(n : ℤ) < x ∧ x < (n : ℤ) := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
  dsimp
  omega

private lemma all_zero {D : Finset ℤ} (hn : 0 < n) (hd : D ∈ allD n) :
    (0 : ℤ) ∈ D := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hd
  exact Finset.mem_image.mpr ⟨(⟨0,hn⟩,⟨0,hn⟩),by simp,by simp⟩

private lemma enc_sub {D E : Finset ℤ} (hd : D ∈ allD n) (he : E ∈ allD n)
    (h : enc n D = enc n E) : D ⊆ E := by
  intro x hx
  have := all_bounds hd hx
  rcases lt_trichotomy x 0 with hl|rfl|hl
  · let d := (-x).toNat
    have hd0 : 0 < d := by dsimp [d]; omega
    have hdn : d < n := by dsimp [d]; omega
    have eq : -(d : ℤ) = x := by dsimp [d]; omega
    by_contra hne
    have e := (enc_neg (D := E) hd0 hdn).mpr (by rwa [eq])
    rw [← h] at e
    exact (enc_neg hd0 hdn).mp e (by rwa [eq])
  · exact all_zero (by omega) he
  · let d := x.toNat
    have hd0 : 0 < d := by dsimp [d]; omega
    have hdn : d < n := by dsimp [d]; omega
    have eq : (d : ℤ) = x := by dsimp [d]; omega
    by_contra hne
    have e := (enc_pos (D := E) hd0 hdn).mpr (by rwa [eq])
    rw [← h] at e
    exact (enc_pos hd0 hdn).mp e (by rwa [eq])



/-- A turn of three comparisons forces one whole anti-diagonal. -/
private theorem triangleT {R : Fin n → Fin n → Prop}
    (trans : ∀ x y z, R x y → R y z → R x z)
    (ha : ∀ x ∈ A, x < n-1) (hb : ∀ x ∈ B, x < n-1)
    (hr : ∀ t : ℕ, t < n-1 →
      ((∀ x y : Fin n, y.val = x.val + (n-1-t) → R x y) ↔ t ∈ A))
    (hf : ∀ t : ℕ, t < n-1 →
      ((∀ x y : Fin n, y.val = x.val + (n-1-t) → R y x) ↔ t ∈ B)) :
    T A B := by
  intro i k l h hik hlk hlh hil hhk
  have e₁ := ha _ hik
  have e₂ := hb _ hlk
  have e₃ := ha _ hlh
  apply (hr (i+h) (by omega)).mp
  intro x y hxy
  let u : Fin n := ⟨x.val + (n-1-(i+k)), by omega⟩
  let v : Fin n := ⟨x.val + (l-i), by omega⟩
  have hxu : R x u := (hr _ e₁).mpr hik x u rfl
  have huv : R u v := (hf _ e₂).mpr hlk v u (by dsimp [u, v]; omega)
  have hvy : R v y := (hr _ e₃).mpr hlh v y (by dsimp [v]; omega)
  exact trans x v y (trans x u v hxu huv) hvy

theorem necessity {p : Equiv.Perm (Fin n)} (hm : 1 ≤ m) (hmb : m < b) (hb : b < n)
    (hn : n < m+b) (hex : Exact p A B) (ha : ∀ x ∈ A, x ≤ n-1-m)
    (hc : ∀ x ∈ B, x ≤ n-1-b) (ham : n-1-m ∈ A) (hcb : n-1-b ∈ B) :
    Good n m b A B := by
  have hA : ∀ x ∈ A, x < n-1 := by
    intro x hx
    have := ha x hx
    omega
  have hB : ∀ x ∈ B, x < n-1 := by
    intro x hx
    have := hc x hx
    omega
  have hr : ∀ t : ℕ, t < n-1 → (Rise p (n-1-t) ↔ t ∈ A) := by
    intro t ht
    simpa only [show n-1-(n-1-t) = t by omega] using
      hex.1 (n-1-t) (by omega) (by omega)
  have hf : ∀ t : ℕ, t < n-1 → (Fall p (n-1-t) ↔ t ∈ B) := by
    intro t ht
    simpa only [show n-1-(n-1-t) = t by omega] using
      hex.2 (n-1-t) (by omega) (by omega)
  refine ⟨ha, hc, ham, hcb, ?_, ?_, ?_, ?_, ?_⟩
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨n-1, by omega⟩
    have hxy : p x ≠ p y := p.injective.ne (by
      intro e
      have := congrArg Fin.val e
      dsimp [x, y] at this
      omega)
    rcases lt_or_gt_of_ne hxy with h | h
    · left
      apply (hr 0 (by omega)).mp
      intro i j hij
      have hi : i = x := Fin.ext (by dsimp [x]; omega)
      have hj : j = y := Fin.ext (by dsimp [y]; omega)
      exact hi.symm ▸ hj.symm ▸ h
    · right
      apply (hf 0 (by omega)).mp
      intro i j hij
      have hi : i = x := Fin.ext (by dsimp [x]; omega)
      have hj : j = y := Fin.ext (by dsimp [y]; omega)
      exact hi.symm ▸ hj.symm ▸ h
  · apply Finset.disjoint_left.mpr
    intro t htA htB
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨n-1-t, by omega⟩
    have e : y.val = x.val + (n-1-t) := by dsimp [x, y]; omega
    exact (lt_asymm ((hr _ (hA _ htA)).mpr htA x y e))
      ((hf _ (hB _ htB)).mpr htB x y e)
  · exact triangleT (R := fun x y => p x < p y)
      (fun _ _ _ => lt_trans) hA hB hr hf
  · exact triangleT (R := fun x y => p y < p x)
      (fun _ _ _ h₁ h₂ => lt_trans h₂ h₁) hB hA hf hr
  · intro i hi j hj hij
    have hi' := hA _ hi
    have hj' := hA _ hj
    apply (hr (i+j-(n-1)) (by omega)).mp
    intro x y hxy
    let u : Fin n := ⟨x.val + (n-1-i), by omega⟩
    exact lt_trans ((hr i hi').mpr hi x u rfl)
      ((hr j hj').mpr hj u y (by dsimp [u]; omega))

private theorem orderRanks (w : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, w i < w j → p i < p j := by
  let val (i : Fin n) := w i * n + i.val
  have mono (i j : Fin n) (h : w i < w j) : val i < val j := by
    have hx := Nat.mul_le_mul_right n (show w i + 1 ≤ w j from h)
    rw [Nat.add_mul, one_mul] at hx
    unfold val
    omega
  have inj : Function.Injective val := by
    intro i j he
    have h : w i = w j := le_antisymm
      (le_of_not_gt (fun h => (mono j i h).ne he.symm))
      (le_of_not_gt (fun h => (mono i j h).ne he))
    unfold val at he
    rw [h] at he
    exact Fin.ext (by omega)
  let D (i : Fin n) := Finset.univ.filter (fun j => val j < val i)
  have l (i : Fin n) : (D i).card < n := by
    have h : D i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have hx := h (Finset.mem_univ i)
      simp [D] at hx
    simpa using Finset.card_lt_card h
  let f (i : Fin n) : Fin n := ⟨(D i).card,l i⟩
  have lt (i j : Fin n) (h : val i < val j) : f i < f j := by
    change (D i).card < (D j).card
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩
    · intro a
      have hx := a (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
      simp [D] at hx
  have hf : Function.Injective f := by
    intro i j h
    exact inj (le_antisymm (le_of_not_gt (fun a => (lt j i a).ne h.symm))
      (le_of_not_gt (fun a => (lt i j a).ne h)))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    fun i j h => lt i j (mono i j h)⟩


private theorem slotMono (n r s x y : ℕ) (h : r < s) (hx : x ≤ n) :
    r * (n+1) + x < s * (n+1) + y := by
  have bound := Nat.mul_le_mul_right (n+1) (show r+1 ≤ s from h)
  rw [Nat.add_mul,one_mul] at bound
  omega

private theorem slotTie (n r s x y : ℕ) (h : r ≤ s) (hxy : x < y) :
    r * (n+1) + x < s * (n+1) + y := by
  have bound := Nat.mul_le_mul_right (n+1) h
  omega

set_option maxHeartbeats 8000000 in
theorem realize (real : OMA.R_oeis_a343419_R3_H2_R1.H1) (hm : 1 ≤ m) (hmb : m < b) (hb : b < n) (hn : n < m+b) (hg : Good n m b A B) :
    ∃ p : Equiv.Perm (Fin n), Exact p A B := by
  obtain ⟨aBound,bBound,_,bTop,zero,disj,ta,tb,closure⟩ := hg
  let q := n-1-b
  have hq : q+1 = n-b := by dsimp [q]; omega
  have separated : ∀ i j, i ∈ A → j ∈ B → i ≠ j := by
    intro i j hi hj eq
    exact Finset.disjoint_left.mp disj hi (eq.symm ▸ hj)
  obtain ⟨r,inj,up,down,both⟩ :=
    real q (fun x => x∈A) (fun x => x∈B) ta tb separated bBound zero
  let L (i : ℕ) := r (true,i)
  let H (i : ℕ) := r (false,i)
  let pre (x : ℕ) := (Finset.range (q+1)).filter fun i => n-1-(x-i) ∈ A
  let rank (x : ℕ) := (pre x).sup (fun i => L i+1)
  let w (x : ℕ) := if x ≤ q then (L x + 1) * (n+1)
    else if b ≤ x then (H (n-1-x) + 1) * (n+1) else rank x * (n+1) + x
  have left (x : ℕ) (h : x ≤ q) : w x = (L x + 1) * (n+1) + 0 := by
    simp [w,h]
  have right (x : ℕ) (h : b ≤ x) : w x = (H (n-1-x) + 1) * (n+1) + 0 := by
    simp [w,show ¬x≤q by omega,h]
  have middle (x : ℕ) (lo : q < x) (hi : x < b) : w x = rank x * (n+1) + x := by
    simp [w,not_le_of_gt lo,not_le_of_gt hi]
  have preMem {x i : ℕ} : i ∈ pre x ↔ i ≤ q ∧ n-1-(x-i) ∈ A := by
    simp only [pre,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  have preLower (x i : ℕ) (mem : i ∈ pre x) : L i+1 ≤ rank x :=
    Finset.le_sup (f:=fun j => L j+1) mem
  have preUpper (x v : ℕ) (all : ∀ i ∈ pre x, L i+1 ≤ v) : rank x ≤ v :=
    Finset.sup_le all
  have prolong (i x y : ℕ) (ix : i < x) (xy : x < y) (yn : y < n)
      (first : n-1-(x-i) ∈ A) (second : n-1-(y-x) ∈ A) :
      n-1-(y-i) ∈ A := by
    have mem := closure _ first _ second (by omega)
    rwa [show n-1-(x-i)+(n-1-(y-x))-(n-1)=n-1-(y-i) by omega] at mem
  have crossUp (x y : ℕ) (lo : x ≤ q) (hi : b ≤ y) (yn : y < n)
      (mem : n-1-(y-x) ∈ A) : L x < H (n-1-y) := by
    apply up x (n-1-y) lo (by omega)
    rwa [show x+(n-1-y) = n-1-(y-x) by omega]
  have riseW (x y : ℕ) (xy : x < y) (yn : y < n) (mem : n-1-(y-x) ∈ A) :
      w x < w y := by
    have gap := aBound _ mem
    have xm : x < b := by omega
    have ym : q < y := by omega
    by_cases low : x ≤ q
    · rw [left x low]
      by_cases high : b ≤ y
      · rw [right y high]
        exact slotMono _ _ _ _ _ (Nat.succ_lt_succ (crossUp x y low high yn mem)) (by omega)
      · rw [middle y ym (by omega)]
        exact slotTie _ _ _ _ _ (preLower y x (preMem.mpr ⟨low,mem⟩)) (by omega)
    rw [middle x (by omega) xm]
    have extended (i : ℕ) (hi : i ∈ pre x) : n-1-(y-i) ∈ A :=
      prolong i x y (by have := (preMem.mp hi).1; omega) xy yn (preMem.mp hi).2 mem
    by_cases high : b ≤ y
    · rw [right y high]
      apply slotMono _ _ _ _ _ _ (by omega)
      apply Nat.lt_succ_of_le
      apply preUpper
      intro i hi
      exact crossUp i y (preMem.mp hi).1 high yn (extended i hi)
    rw [middle y ym (by omega)]
    apply slotTie _ _ _ _ _ _ xy
    apply preUpper
    intro i hi
    exact preLower y i (preMem.mpr ⟨(preMem.mp hi).1,extended i hi⟩)
  have fallW (x y : ℕ) (xy : x < y) (yn : y < n) (mem : n-1-(y-x) ∈ B) :
      w y < w x := by
    have gap := bBound _ mem
    have lo : x ≤ q := by omega
    have hi : b ≤ y := by omega
    have h : H (n-1-y) < L x := by
      apply down x (n-1-y) lo (by omega)
      rwa [show x+(n-1-y) = n-1-(y-x) by omega]
    rw [right y hi,left x lo]
    exact slotMono _ _ _ _ _ (Nat.succ_lt_succ h) (by omega)
  have smallUp (d : ℕ) (hd : 0 < d) (db : d < b) :
      ∃ x y : ℕ, y = x+d ∧ y < n ∧ w x < w y := by
    let u := q+1
    have ul : q < u := by dsimp [u];omega
    have ub : u < b := by dsimp [u];omega
    have un : u+d < n := by dsimp [u];omega
    have empty : rank u ≤ 0 := by
      apply preUpper
      intro i hi
      have bound := aBound _ (preMem.mp hi).2
      dsimp [u] at bound
      omega
    refine ⟨u,u+d,rfl,un,?_⟩
    rw [middle u ul ub]
    by_cases high : b ≤ u+d
    · rw [right _ high]
      exact slotMono _ _ _ _ _ (by omega) (by omega)
    rw [middle _ (by omega) (by omega)]
    exact slotTie _ _ _ _ _ (by omega) (by omega)
  have smallDown (d : ℕ) (hd : 0 < d) (db : d < b) (missing : n-1-d ∉ A) :
      ∃ x y : ℕ, y = x+d ∧ y < n ∧ w y < w x := by
    obtain ⟨j,hj,top⟩ := Finset.exists_max_image (Finset.range (q+1)) L
      ⟨0,Finset.mem_range.mpr (by omega)⟩
    have jq : j ≤ q := by simpa using hj
    have strictly (i : ℕ) (hi : i ≤ q) (ne : i ≠ j) : L i < L j := by
      refine lt_of_le_of_ne (top i (Finset.mem_range.mpr (by omega))) ?_
      intro eq
      have same := inj (true,i) (true,j) hi jq eq
      exact ne (congrArg Prod.snd same)
    have allHigh (i : ℕ) (hi : i ≤ q) : H i < L j := by
      have cmp : H i < L (q-i) := by
        apply down (q-i) i (by omega) hi
        rw [Nat.sub_add_cancel hi]
        exact bTop
      exact lt_of_lt_of_le cmp (top _ (Finset.mem_range.mpr (by omega)))
    let y := j+d
    have yn : y < n := by dsimp [y];omega
    have jy : j < y := by dsimp [y];omega
    refine ⟨j,y,rfl,yn,?_⟩
    rw [left j jq]
    by_cases low : y ≤ q
    · rw [left y low]
      exact slotMono _ _ _ _ _ (Nat.succ_lt_succ (strictly y low (by omega))) (by omega)
    by_cases high : b ≤ y
    · rw [right y high]
      exact slotMono _ _ _ _ _ (Nat.succ_lt_succ (allHigh _ (by omega))) (by omega)
    rw [middle y (by omega) (by omega)]
    apply slotMono _ _ _ _ _ _ (by omega)
    apply Nat.lt_succ_of_le
    apply preUpper
    intro i hi
    apply strictly i (preMem.mp hi).1
    intro eq
    have wanted := (preMem.mp hi).2
    rw [show y-i=d by dsimp [y];omega] at wanted
    exact missing wanted
  have freshWitness (d : ℕ) (dn : d < n) (db : b ≤ d) (na : n-1-d ∉ A)
      (nb : n-1-d ∉ B) :
      (∃ x y : ℕ, y = x+d ∧ y < n ∧ w y < w x) ∧
      (∃ x y : ℕ, y = x+d ∧ y < n ∧ w x < w y) := by
    obtain ⟨⟨i,hi,j,hj,ij,neg⟩,⟨k,hk,l,hl,kl,pos⟩⟩ :=
      both (n-1-d) (by omega) na nb
    constructor
    · refine ⟨i,n-1-j,by omega,by omega,?_⟩
      rw [right _ (by omega),left i hi,show n-1-(n-1-j) = j by omega]
      exact slotMono _ _ _ _ _ (Nat.succ_lt_succ neg) (by omega)
    · refine ⟨k,n-1-l,by omega,by omega,?_⟩
      rw [left k hk,right _ (by omega),show n-1-(n-1-l) = l by omega]
      exact slotMono _ _ _ _ _ (Nat.succ_lt_succ pos) (by omega)
  obtain ⟨p,hp⟩ := orderRanks (n:=n) (fun i => w i.val)
  have againstRise (d : ℕ) (pure : Rise p d)
      (wit : ∃ x y : ℕ, y = x+d ∧ y < n ∧ w y < w x) : False := by
    obtain ⟨x,y,e,yn,lt⟩ := wit
    let i : Fin n := ⟨x,by omega⟩
    let j : Fin n := ⟨y,yn⟩
    exact (pure i j e).asymm (hp j i lt)
  have againstFall (d : ℕ) (pure : Fall p d)
      (wit : ∃ x y : ℕ, y = x+d ∧ y < n ∧ w x < w y) : False := by
    obtain ⟨x,y,e,yn,lt⟩ := wit
    let i : Fin n := ⟨x,by omega⟩
    let j : Fin n := ⟨y,yn⟩
    exact (pure i j e).asymm (hp i j lt)
  refine ⟨p,?_,?_⟩
  · intro d hd dn
    constructor
    · intro pure
      by_contra na
      apply againstRise d pure
      by_cases db : d < b
      · exact smallDown d hd db na
      by_cases yes : n-1-d ∈ B
      · refine ⟨0,d,by omega,dn,fallW 0 d hd dn ?_⟩
        simpa using yes
      exact (freshWitness d dn (by omega) na yes).1
    · intro mem i j e
      apply hp
      exact riseW i.val j.val (by omega) j.isLt (by rwa [show j.val-i.val = d by omega])
  · intro d hd dn
    constructor
    · intro pure
      by_contra nb
      apply againstFall d pure
      by_cases db : d < b
      · exact smallUp d hd db
      by_cases yes : n-1-d ∈ A
      · refine ⟨0,d,by omega,dn,riseW 0 d hd dn ?_⟩
        simpa using yes
      exact (freshWitness d dn (by omega) yes nb).2
    · intro mem i j e
      apply hp
      exact fallW i.val j.val (by omega) j.isLt (by rwa [show j.val-i.val = d by omega])



private lemma enc_good {D : Finset ℤ} (hm : 1 ≤ m) (hmb : m < b) (hb : b < n)
    (hn : n < m+b) (h : D ∈ layer n m b) :
    enc n D ∈ profiles n m b := by
  obtain ⟨hd,_,u,v,h1,h2⟩ := Finset.mem_filter.mp h
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hd
  apply mem_profiles.mpr
  refine necessity (p := p.symm) hm hmb hb hn (exact_enc p.symm) ?_ ?_
    ((enc_pos hm (hmb.trans hb)).mpr u) ((enc_neg (by omega) hb).mpr v)
  · intro t ht
    obtain ⟨r,w⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp r
    by_contra! bad
    exact w (h1 (n-1-t) (by omega) (by omega))
  · intro t ht
    obtain ⟨r,w⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp r
    by_contra! bad
    exact w (h2 (n-1-t) (by omega) (by omega))

private lemma enc_of_exact {p : Equiv.Perm (Fin n)} (hm : 1 ≤ m) (hmb : m < b)
    (hb : b < n) (hg : Good n m b A B) (he : Exact p A B) :
    enc n (diffSet n p.symm) = (A,B) := by
  have h := exact_enc p
  refine Prod.ext ?_ ?_
  · ext t
    by_cases ht : t < n-1
    · have hd : 0 < n-1-t := by omega
      have hu : n-1-t < n := by omega
      have w := (h.1 _ hd hu).symm.trans (he.1 _ hd hu)
      rwa [show n-1-(n-1-t) = t by omega] at w
    · have out : t ∉ A := fun a => by have := hg.1 t a; omega
      simp [enc,ht,out]
  · ext t
    by_cases ht : t < n-1
    · have hd : 0 < n-1-t := by omega
      have hu : n-1-t < n := by omega
      have w := (h.2 _ hd hu).symm.trans (he.2 _ hd hu)
      rwa [show n-1-(n-1-t) = t by omega] at w
    · have out : t ∉ B := fun a => by have := hg.2.1 t a; omega
      simp [enc,ht,out]

private lemma layer_of_exact {p : Equiv.Perm (Fin n)} (hm : 1 ≤ m) (hmb : m < b)
    (hb : b < n) (hg : Good n m b A B) (he : Exact p A B) :
    diffSet n p.symm ∈ layer n m b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.symm,Finset.mem_univ _,rfl⟩,
    hmb.ne, (noPos hm p).mpr ((he.1 m hm (by omega)).mpr hg.2.2.1),
    (noNeg (by omega) p).mpr ((he.2 b (by omega) hb).mpr hg.2.2.2.1),?_,?_⟩
  · intro d hd hd'
    by_contra hf
    have hs := hg.1 _ ((he.1 d hd (by omega)).mp ((noPos hd p).mp hf))
    omega
  · intro d hd hd'
    by_contra hf
    have hs := hg.2.1 _ ((he.2 d hd (by omega)).mp ((noNeg hd p).mp hf))
    omega

private lemma count_eq (real : OMA.R_oeis_a343419_R3_H2_R1.H1)
    (hm : 1 ≤ m) (hmb : m < b) (hb : b < n) (hn : n < m+b) :
    (layer n m b).card = (profiles n m b).card := by
  refine Finset.card_bij (fun D _ => enc n D) (fun _ => enc_good hm hmb hb hn) ?_ ?_
  · intro D hd E he eq
    have hd' := (Finset.mem_filter.mp hd).1
    have he' := (Finset.mem_filter.mp he).1
    exact Finset.Subset.antisymm (enc_sub hd' he' eq) (enc_sub he' hd' eq.symm)
  · rintro ⟨A,B⟩ h
    have hg := mem_profiles.mp h
    obtain ⟨p,he⟩ := realize real hm hmb hb hn hg
    exact ⟨diffSet n p.symm,layer_of_exact hm hmb hb hg he,enc_of_exact hm hmb hb hg he⟩

end CountGap

open CountGap

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1.H2 := by
  intro real U F C n m b hm hmn hb hbn hn hmb
  have hf : F n m b = (layer n m b).card := by
    dsimp only [F,U,layer,allD]
    apply congrArg Finset.card
    ext d
    simp only [Finset.mem_filter,tags]
  have hc : C n m b = (profiles n (min m b) (max m b)).card := by
    rfl
  rw [hf,hc]
  rcases lt_or_gt_of_ne hmb with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact count_eq real hm h hbn hn
  · rw [min_eq_right h.le,max_eq_left h.le,symmetry]
    exact count_eq real hb h hmn (by omega)

