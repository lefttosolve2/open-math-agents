import OMAReductions.R_oeis_a343419_R3_H2_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266134
-- The aggregate estimate only needs two separate bounds by sign (H1),
-- a one-copy estimate on q=1 (H2), the even central injection (H3)
-- and a finite sum inequality (H4). The two signs may use the same
-- targets in H1: H4 gives them distinct copies where needed.
namespace OMA.R_oeis_a343419_R3_H2_R1_H3_R1
open scoped Classical

def H1 : Prop :=
  let profiles (n m b : ℕ) :=
    let M := n-1-m
    let q := n-1-b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)
  let L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  let posF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.1
  let negF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.2
  ∀ n m b : ℕ, (m,b) ∈ L n →
    (2*m < n → (posF n m b).card ≤ (profiles (n-1) m b).card) ∧
    (2*m ≤ n → (negF n m b).card ≤ (profiles (n-1) m b).card)

def H2 : Prop :=
  let profiles (n m b : ℕ) :=
    let M := n-1-m
    let q := n-1-b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)
  let L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  ∀ n m b : ℕ, (m,b) ∈ L n → 2*m+3 ≤ n → b = n-2 →
    (profiles n m b).card ≤ (profiles (n-1) m b).card

def H3 : Prop :=
  let profiles (n m b : ℕ) :=
    let M := n-1-m
    let q := n-1-b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)
  let L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  let center (n : ℕ) := (L n).filter fun x => n = 2*x.1+2
  let upper (n : ℕ) := (L n).filter fun x => n < 2*x.1
  let negF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.2
  ∀ n : ℕ, (∑ x ∈ center n, (negF n x.1 x.2).card) ≤
      ∑ x ∈ upper n, (profiles (n-1) x.1 x.2).card

def H4 : Prop :=
  let L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  let center (n : ℕ) := (L n).filter fun x => n = 2*x.1+2
  let upper (n : ℕ) := (L n).filter fun x => n < 2*x.1
  ∀ (n : ℕ) (X P D Y Z : ℕ → ℕ → ℕ),
    (∀ m b, (m,b) ∈ L n → X m b = P m b + D m b) →
    (∀ m b, (m,b) ∈ L n → n < 2*m → X m b ≤ Y m b) →
    (∀ m b, (m,b) ∈ L n → n = 2*m → P m b ≤ Y m b) →
    (∀ m b, (m,b) ∈ L n → n = 2*m+1 → D m b = 0) →
    (∀ m b, (m,b) ∈ L n → 2*m < n → P m b ≤ Z m b) →
    (∀ m b, (m,b) ∈ L n → 2*m ≤ n → D m b ≤ Z m b) →
    (∀ m b, (m,b) ∈ L n → 2*m+3 ≤ n → b = n-2 → X m b ≤ Z m b) →
    (∀ m b, (m,b) ∈ L n → b < n-2 → Z m b = Y (m+1) (b+1)) →
    ((∑ x ∈ center n, D x.1 x.2) ≤ ∑ x ∈ upper n, Z x.1 x.2) →
    (∑ x ∈ L n, X x.1 x.2) ≤ ∑ x ∈ L n, (Z x.1 x.2 + Y x.1 x.2)

lemma folded (n : ℕ) (f : ℕ × ℕ → ℕ)
    (flip : ∀ a b, f (a,b) = f (b,a))
    (diag : ∀ a, f (a,a) = 0) :
  let S := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2
  let L := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  (∑ x ∈ S, f x) = 2 * ∑ x ∈ L, f x := by
  intro S L
  let R := S.filter fun x => x.2 < x.1
  have hr : (∑ x ∈ R, f x) = ∑ x ∈ L, f x := by
    refine Finset.sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp only [R,S,L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Prod.swap_prod_mk] at *
      omega
    · rintro ⟨a,b⟩ h
      simp only [R,S,L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Prod.swap_prod_mk] at *
      omega
    · intro x _
      exact Prod.swap_swap x
    · intro x _
      exact Prod.swap_swap x
    · intro x _
      exact flip _ _
  have hu : S.filter (fun x => x.1 < x.2) = L := by
    simp only [L,S,Finset.filter_filter]
  have hl : ((S.filter (fun x => ¬x.1 < x.2)).filter fun x => x.2 < x.1) = R := by
    ext x
    simp only [R,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,not_lt.mpr h.2.le⟩,h.2⟩⟩
  have hd : (∑ x ∈ (S.filter (fun x => ¬x.1 < x.2)).filter
      (fun x => ¬x.2 < x.1), f x) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hx
    simp only [Finset.mem_filter] at hx
    have : a = b := by omega
    subst b
    exact diag a
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x.1 < x.2) f,
    ← Finset.sum_filter_add_sum_filter_not (S.filter (fun x => ¬x.1 < x.2))
      (fun x => x.2 < x.1) f,
    hu,hl,hd,hr,two_mul,Nat.add_zero]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a343419_R3_H2_R1.H3 := by
  intro single bd spill sums
  unfold OMA.R_oeis_a343419_R3_H2_R1.H3
  intro C V n hn S
  let profiles (n m b : ℕ) :=
    let M := n-1-m
    let q := n-1-b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)
  let L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
  let posF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.1
  let negF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.2
  let X (m b : ℕ) := (profiles n m b).card
  let P (m b : ℕ) := (posF n m b).card
  let D (m b : ℕ) := (negF n m b).card
  let Y (m b : ℕ) := (profiles (n-1) (m-1) (b-1)).card
  let Z (m b : ℕ) := (profiles (n-1) m b).card
  have lim {m b} (h : (m,b) ∈ L n) :
      3 ≤ n ∧ 1 ≤ m ∧ m < b ∧ b ≤ n-2 := by
    simp only [L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    omega
  have splitX (m b) (_h : (m,b) ∈ L n) : X m b = P m b + D m b := by
    have other : negF n m b =
        (profiles n m b).filter (fun z => ¬ 0 ∈ z.1) := by
      ext z
      simp only [negF,Finset.mem_filter]
      refine and_congr_right fun hz => ?_
      have hz' := (Finset.mem_filter.mp hz).2
      have union : 0 ∈ z.1 ∨ 0 ∈ z.2 := hz'.2.2.1
      have sep : 0 ∈ z.1 → 0 ∈ z.2 → False := fun u v => Finset.disjoint_left.mp hz'.2.2.2.1 u v
      exact ⟨fun b' a' => sep a' b',fun a' => union.resolve_left a'⟩
    dsimp only [X,D,P,posF]
    rw [other]
    exact (Finset.card_filter_add_card_filter_not (s := profiles n m b) (fun z => 0 ∈ z.1)).symm
  have flip (j a b : ℕ) : V j (a,b) = V j (b,a) := by
    dsimp only [V,C]
    rw [min_comm a b,max_comm a b]
    simp only [eq_comm (a := a) (b := b)]
  have fwd (j m b : ℕ) (h : m < b) : V j (m,b) = (profiles j m b).card := by
    simp only [V,C,profiles,if_neg h.ne,min_eq_left h.le,max_eq_right h.le]
  have high (m b) (h : (m,b) ∈ L n) (gt : n < 2*m) : X m b ≤ Y m b := by
    obtain ⟨hn',hm,hmb,_⟩ := lim h
    have w := OMA.R_oeis_a343419_R3_H2_R1.high_transfer n m b hn' hm hmb gt
    change C n m b = C (n-1) (m-1) (b-1) at w
    have e : m-1 < b-1 := by omega
    have ee : V n (m,b) = V (n-1) (m-1,b-1) := by
      simp only [V,if_neg e.ne,if_neg hmb.ne,w]
    rw [fwd _ _ _ hmb,fwd _ _ _ e] at ee
    exact ee.le
  have eqcase (m b) (h : (m,b) ∈ L n) (hnm : n = 2*m) : P m b ≤ Y m b := by
    obtain ⟨_,hm,_,_⟩ := lim h
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,hzero⟩ := Finset.mem_filter.mp hz
    obtain ⟨hmem,a,b',c,d,e,f,_⟩ := Finset.mem_filter.mp hz
    dsimp only [profiles]
    rw [show n-1-1-(m-1)=n-1-m by omega, show n-1-1-(b-1)=n-1-b by omega]
    refine Finset.mem_filter.mpr ⟨hmem,a,b',c,d,e,f,?_⟩
    have sub := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).1
    intro i hi j hj ge
    have iL := Finset.mem_range.mp (sub hi)
    have jL := Finset.mem_range.mp (sub hj)
    rwa [show i+j-(n-1-1)=0 by omega]
  have odd (m b) (h : (m,b) ∈ L n) (hnm : n = 2*m+1) : D m b = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hzero⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,a,_,_,d,_,_,closed⟩ := Finset.mem_filter.mp hz
    have az := closed _ a _ a (by omega)
    rw [show n-1-m+(n-1-m)-(n-1)=0 by omega] at az
    exact Finset.disjoint_left.mp d az hzero
  have agg : (∑ x ∈ L n, X x.1 x.2) ≤ ∑ x ∈ L n, (Z x.1 x.2 + Y x.1 x.2) :=
    sums n X P D Y Z splitX high eqcase odd
      (fun m b h => (single n m b h).1)
      (fun m b h => (single n m b h).2)
      (bd n) (fun m b _ _ => by simp [Z,Y]) (spill n)
  let W (x : ℕ × ℕ) := V (n-1) x + V (n-1) (x.1-1,x.2-1)
  have wf (a b) : W (a,b) = W (b,a) :=
    congrArg₂ (· + ·) (flip _ _ _) (flip _ _ _)
  rw [folded n (V n) (flip n) (fun a => by simp [V]),
      folded n W wf (fun a => by simp [W,V])]
  apply Nat.mul_le_mul_left
  have left : (∑ x ∈ L n, V n x) = ∑ x ∈ L n, X x.1 x.2 := by
    apply Finset.sum_congr rfl
    rintro ⟨m,b⟩ h
    exact fwd n m b (lim h).2.2.1
  have right : (∑ x ∈ L n, W x) = ∑ x ∈ L n, (Z x.1 x.2 + Y x.1 x.2) := by
    apply Finset.sum_congr rfl
    rintro ⟨m,b⟩ h
    obtain ⟨_,hm,hmb,_⟩ := lim h
    exact congrArg₂ (· + ·) (fwd _ m b hmb) (fwd _ (m-1) (b-1) (by omega))
  exact left.le.trans (agg.trans right.ge)

end OMA.R_oeis_a343419_R3_H2_R1_H3_R1
