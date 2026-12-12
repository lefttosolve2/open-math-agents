import OMAReductions.R_oeis_a343419_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266134
noncomputable section
open scoped Classical
namespace Agg343

def T (A B : Finset ℕ) := ∀ i k l h : ℕ,
  i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A

def Good (n m b : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ x ∈ A, x ≤ n-1-m) ∧ (∀ x ∈ B, x ≤ n-1-b) ∧
  n-1-m ∈ A ∧ n-1-b ∈ B ∧ (0 ∈ A ∨ 0 ∈ B) ∧
  Disjoint A B ∧ T A B ∧ T B A ∧
  (∀ x ∈ A, ∀ y ∈ A, n-1 ≤ x+y → x+y-(n-1) ∈ A)

def profiles (n m b : ℕ) :=
  let M := n-1-m
  let q := n-1-b
  let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
  let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
    i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
  I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
    Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
    (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)

lemma mem_profiles {n m b : ℕ} {A B : Finset ℕ} :
    (A,B) ∈ profiles n m b ↔ Good n m b A B := by
  simp only [profiles,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,
    Finset.subset_iff,Finset.mem_range,Nat.lt_succ_iff,Good,T,and_assoc]


def posF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.1
def negF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.2
def L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
def center (n : ℕ) := (L n).filter fun x => n = 2*x.1+2
def upper (n : ℕ) := (L n).filter fun x => n < 2*x.1

lemma mem_L {n : ℕ} {x : ℕ × ℕ} :
    x ∈ L n ↔ 1 ≤ x.1 ∧ x.1 ≤ n-2 ∧ 1 ≤ x.2 ∧ x.2 ≤ n-2 ∧ n+1 < x.1+x.2 ∧ x.1 < x.2 := by
  simp only [L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,and_assoc]


/- Remove the endpoints before shifting.  The same cut works on both
   colours: m and 0 are absent from P, and E is bounded by m-3. -/
private def spDown (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter fun x => 0 < x ∧ x < m).image Nat.pred

private lemma mem_spDown {m i : ℕ} {S : Finset ℕ} :
    i ∈ spDown m S ↔ i + 1 ∈ S ∧ i + 1 < m := by
  simp only [spDown, Finset.mem_image, Finset.mem_filter, Nat.pred_eq_sub_one]
  constructor
  · rintro ⟨x, ⟨hx, hpos, hlt⟩, heq⟩
    have e : i + 1 = x := by omega
    exact ⟨e.symm ▸ hx, by omega⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨i+1, ⟨hx, by omega, hlt⟩, by omega⟩

private lemma spDownT {m : ℕ} {S U : Finset ℕ} (ht : T S U) :
    T (spDown m S) (spDown m U) := by
  intro i k l h hik hlk hlh hil hhk
  rw [mem_spDown] at hik hlk hlh ⊢
  refine ⟨?_, by omega⟩
  rw [Nat.add_assoc]
  apply ht i (k+1) l (h+1)
  · simpa only [← Nat.add_assoc] using hik.1
  · simpa only [← Nat.add_assoc] using hlk.1
  · simpa only [← Nat.add_assoc] using hlh.1
  · exact hil
  · omega

private abbrev SpPoint := Σ _ : ℕ × ℕ, Finset ℕ × Finset ℕ

private def spDecode (n : ℕ) (z : SpPoint) : SpPoint :=
  let m := (n-2)/2
  if 0 ∈ z.2.1 then
    ⟨(m,z.1.2), insert (m+1) (z.2.1.image Nat.succ), insert 0 (z.2.2.image Nat.succ)⟩
  else
    ⟨(m,z.1.1), insert (m+1) (z.2.2.image Nat.succ), insert 0 (z.2.1.image Nat.succ)⟩

private lemma spDestination {m n a b : ℕ} {U V : Finset ℕ}
    (hn : n = 2*m+2) (hba : b < a) (ha : a+2 ≤ m)
    (hU : ∀ x ∈ U, x ≤ a) (hV : ∀ x ∈ V, x ≤ b)
    (hUa : a ∈ U) (hVb : b ∈ V) (hz : 0 ∈ U ∨ 0 ∈ V)
    (hd : Disjoint U V) (h₁ : T U V) (h₂ : T V U) :
    (2*m-a,2*m-b) ∈ upper n ∧
    (U,V) ∈ profiles (n-1) (2*m-a) (2*m-b) := by
  constructor
  · simp only [upper, Finset.mem_filter, mem_L]
    omega
  · rw [mem_profiles]
    unfold Good
    rw [show n-1-1-(2*m-a) = a by omega, show n-1-1-(2*m-b) = b by omega]
    refine ⟨hU, hV, hUa, hVb, hz, hd, h₁, h₂, ?_⟩
    intro i hi j hj hs
    have := hU i hi
    have := hU j hj
    omega

private lemma spRestore {m t : ℕ} {S : Finset ℕ} (ht : t ∈ S)
    (hs : ∀ x ∈ S, x ≠ t → 0 < x ∧ x < m) :
    insert t ((spDown m S).image Nat.succ) = S := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_image, mem_spDown, Nat.succ_eq_add_one]
  constructor
  · rintro (rfl | ⟨y, ⟨hy, _⟩, rfl⟩)
    · exact ht
    · exact hy
  · intro hx
    by_cases e : x = t
    · exact Or.inl e
    have hh := hs x hx e
    have eq : x - 1 + 1 = x := by omega
    exact Or.inr ⟨x-1, ⟨eq.symm ▸ hx, by omega⟩, eq⟩

theorem spill (n : ℕ) :
    (∑ x ∈ center n, (negF n x.1 x.2).card) ≤
      ∑ x ∈ upper n, (profiles (n-1) x.1 x.2).card := by
  let C : Finset SpPoint := (center n).sigma (fun x => negF n x.1 x.2)
  let U : Finset SpPoint := (upper n).sigma (fun x => profiles (n-1) x.1 x.2)
  suffices C.card ≤ U.card by
    simpa only [C, U, Finset.card_sigma] using this
  apply Finset.card_le_card_of_surjOn (spDecode n)
  rintro ⟨⟨m,b⟩, ⟨P,E⟩⟩ hc
  change (⟨(m,b), (P,E)⟩ : SpPoint) ∈ C at hc
  simp only [C, Finset.mem_sigma, center, negF, Finset.mem_filter,
    mem_L, mem_profiles] at hc
  obtain ⟨⟨⟨hm, hmn, hb, hbn, hsum, hlt⟩, hn⟩, hgood, hE0⟩ := hc
  obtain ⟨hP, hE, hPM, hEq, _, hd, hT, hT', hadd⟩ := hgood
  rw [show n-1-m = m+1 by omega] at hP hPM
  have hP1 : 1 ∈ P := by
    have := hadd _ hPM _ hPM (by omega)
    rwa [show m+1+(m+1)-(n-1) = 1 by omega] at this
  have hPm : m ∉ P := by
    intro ht
    have := hadd _ ht _ hPM (by omega)
    rw [show m+(m+1)-(n-1) = 0 by omega] at this
    exact Finset.disjoint_left.mp hd this hE0
  let S := spDown m P
  let V := spDown m E
  let q := n-1-b-1
  have hS0 : 0 ∈ S := mem_spDown.mpr ⟨hP1, by omega⟩
  have hVq : q ∈ V := by
    apply mem_spDown.mpr
    rw [show q+1 = n-1-b by unfold q; omega]
    exact ⟨hEq, by omega⟩
  have hV : ∀ x ∈ V, x ≤ q := by
    intro x hx
    have := hE _ (mem_spDown.mp hx).1
    unfold q
    omega
  have hdis : Disjoint S V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (mem_spDown.mp hx).1 (mem_spDown.mp hy).1
  have hV0 : 0 ∉ V := Finset.disjoint_left.mp hdis hS0
  let a := S.max' ⟨0,hS0⟩
  have hSa : a ∈ S := S.max'_mem _
  have hS : ∀ x ∈ S, x ≤ a := fun x h => Finset.le_max' S x h
  have ha : a+2 ≤ m := by have := (mem_spDown.mp hSa).2; omega
  have hne : a ≠ q := by
    intro e
    exact Finset.disjoint_left.mp hdis hSa (e.symm ▸ hVq)
  have rp : insert (m+1) (S.image Nat.succ) = P := by
    apply spRestore hPM
    intro x hx hne'
    have := hP x hx
    have hp : x ≠ 0 := by rintro rfl; exact Finset.disjoint_left.mp hd hx hE0
    have hp' : x ≠ m := by rintro rfl; exact hPm hx
    omega
  have re : insert 0 (V.image Nat.succ) = E := by
    apply spRestore hE0
    intro x hx hne'
    have := hE x hx
    omega
  have em : (n-2)/2 = m := by omega
  have eb : 2*m-q = b := by unfold q; omega
  rcases lt_or_gt_of_ne hne with h | h
  · have dest := spDestination hn h (by unfold q; omega) hV hS hVq hSa
      (Or.inr hS0) hdis.symm (spDownT hT') (spDownT hT)
    refine ⟨⟨(2*m-q, 2*m-a), (V,S)⟩, ?_, ?_⟩
    · change (⟨(2*m-q, 2*m-a), (V,S)⟩ : SpPoint) ∈ U
      exact Finset.mem_sigma.mpr dest
    · simp only [spDecode, if_neg hV0, em, eb, rp, re]
  · have dest := spDestination hn h ha hS hV hSa hVq
      (Or.inl hS0) hdis (spDownT hT) (spDownT hT')
    refine ⟨⟨(2*m-a, 2*m-q), (S,V)⟩, ?_, ?_⟩
    · change (⟨(2*m-a, 2*m-q), (S,V)⟩ : SpPoint) ∈ U
      exact Finset.mem_sigma.mpr dest
    · simp only [spDecode, if_pos hS0, em, eb, rp, re]

end Agg343
end

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1_H3_R1.H3 :=
  Agg343.spill
