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


-- At q = 1 the negative output is {0}. In the positive output the bit at
-- 1 records the original negative sign at 0. The simultaneous presence of
-- 1 and m-1 signals that both unshifted bits 2,m were inserted.
theorem boundary (n m b : ℕ) (hx : (m,b) ∈ L n) (h : 2*m+3 ≤ n) (hb : b = n-2) :
    (profiles n m b).card ≤ (profiles (n-1) m b).card := by
  have hl := mem_L.mp hx
  simp only at hl
  have h4 : 4 ≤ m := by omega
  have hq : n-1-b = 1 := by omega
  have hq0 : n-1-1-b = 0 := by omega
  let flag (A B : Finset ℕ) := 0 ∈ B ∧ 2 ∉ A
  let f (A B : Finset ℕ) := ((Finset.range (n-1-1-m+1)).filter fun x =>
    x+1 ∈ A ∨ flag A B ∧ (x+1 = 2 ∨ x+1 = m))
  have memf : ∀ {A B : Finset ℕ}, Good n m b A B → ∀ x,
      x ∈ f A B ↔ x+1 ∈ A ∨ flag A B ∧ (x+1 = 2 ∨ x+1 = m) := by
    intro A B H x
    simp only [f, Finset.mem_filter, Finset.mem_range]
    refine and_iff_right_of_imp ?_
    rintro (hxA | ⟨_, he⟩)
    · have := H.1 _ hxA
      omega
    · omega
  have sign : ∀ {A B : Finset ℕ}, Good n m b A B →
      (0 ∈ A ↔ 0 ∉ B) ∧ (2 ∈ A → 0 ∈ B) ∧ (m ∈ A → 0 ∈ A) := by
    intro A B H
    obtain ⟨_, _, hM, h1, hz, hd, _, hBA, hsum⟩ := H
    rw [hq] at h1
    refine ⟨⟨fun hA hB => Finset.disjoint_left.mp hd hA hB,
      fun hB => hz.resolve_right hB⟩, ?_, ?_⟩
    · intro ha
      exact hBA 0 1 1 0 h1 ha h1 (by decide) (by decide)
    · intro ha
      have ht := hsum m ha _ hM (by omega)
      rwa [show m+(n-1-m)-(n-1) = 0 by omega] at ht
  have readBits : ∀ {A B : Finset ℕ}, Good n m b A B →
      (1 ∈ f A B ↔ 0 ∈ B) ∧
      (1 ∈ f A B ∧ m-1 ∈ f A B ↔ flag A B) := by
    intro A B H
    obtain ⟨hz, h2, hm⟩ := sign H
    have first : 1 ∈ f A B ↔ 0 ∈ B := by
      rw [memf H]
      change (2 ∈ A ∨ flag A B ∧ (2 = 2 ∨ 2 = m)) ↔ _
      unfold flag
      tauto
    refine ⟨first, ?_⟩
    rw [first, memf H, show m-1+1 = m by omega]
    unfold flag
    tauto
  have recover : ∀ {A B : Finset ℕ}, Good n m b A B → ∀ x,
      x+1 ∈ A ↔ x ∈ f A B ∧ ¬ (flag A B ∧ (x+1 = 2 ∨ x+1 = m)) := by
    intro A B H x
    obtain ⟨hz, _, hm⟩ := sign H
    rw [memf H]
    constructor
    · intro hxA
      refine ⟨Or.inl hxA, ?_⟩
      rintro ⟨⟨hB, h2⟩, he | he⟩
      · exact h2 (he ▸ hxA)
      · exact hz.mp (hm (he ▸ hxA)) hB
    · exact fun hh => hh.1.resolve_right hh.2
  apply Finset.card_le_card_of_injOn
    (fun z : Finset ℕ × Finset ℕ => (f z.1 z.2, ({0} : Finset ℕ)))
  · rintro ⟨A, B⟩ hAB
    have H : Good n m b A B := mem_profiles.mp hAB
    apply mem_profiles.mpr
    change Good (n-1) m b (f A B) {0}
    have ub : ∀ x ∈ f A B, x ≤ n-1-1-m := by
      intro x hxF
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hxF).1)
    have no0 : 0 ∉ f A B := by
      intro h0
      have h1 := H.2.2.2.1
      rw [hq] at h1
      rcases (memf H 0).mp h0 with hA | ⟨_, he⟩
      · exact Finset.disjoint_left.mp H.2.2.2.2.2.1 hA h1
      · omega
    refine ⟨ub, ?_, ?_, ?_, Or.inr (by simp), ?_, ?_, ?_, ?_⟩
    · simp
    · apply (memf H _).mpr
      left
      rw [show n-1-1-m+1 = n-1-m by omega]
      exact H.2.2.1
    · simp [hq0]
    · exact Finset.disjoint_singleton_right.mpr no0
    · intro i k l j ha hb hc hi hj
      have he := Finset.mem_singleton.mp hb
      exact (no0 ((show i+k = 0 by omega) ▸ ha)).elim
    · intro i k l j ha hb hc hi hj
      have he := Finset.mem_singleton.mp ha
      have hg := Finset.mem_singleton.mp hc
      exact (no0 ((show l+k = 0 by omega) ▸ hb)).elim
    · intro x ha y hbF he
      have hxb := ub _ ha
      have hyb := ub _ hbF
      have hxA : x+1 ∈ A := ((memf H x).mp ha).resolve_right (by omega)
      have hyA : y+1 ∈ A := ((memf H y).mp hbF).resolve_right (by omega)
      apply (memf H _).mpr
      left
      rw [show x+y-(n-1-1)+1 = (x+1)+(y+1)-(n-1) by omega]
      exact H.2.2.2.2.2.2.2.2 _ hxA _ hyA (by omega)
  · rintro ⟨A,B⟩ hAB ⟨C,D⟩ hCD he
    have H : Good n m b A B := mem_profiles.mp hAB
    have K : Good n m b C D := mem_profiles.mp hCD
    have hf : f A B = f C D := congrArg Prod.fst he
    have hzero : 0 ∈ B ↔ 0 ∈ D := by
      rw [← (readBits H).1, ← (readBits K).1, hf]
    have hflag : flag A B ↔ flag C D := by
      rw [← (readBits H).2, ← (readBits K).2, hf]
    apply Prod.ext
    · change A = C
      ext x
      cases x with
      | zero => rw [(sign H).1, (sign K).1, hzero]
      | succ x => rw [recover H x, recover K x, hf, hflag]
    · change B = D
      ext x
      by_cases z : x = 0
      · subst x
        exact hzero
      by_cases o : x = 1
      · subst x
        rw [← hq]
        exact iff_of_true H.2.2.2.1 K.2.2.2.1
      constructor
      · intro hxB
        have := H.2.1 _ hxB
        omega
      · intro hxD
        have := K.2.1 _ hxD
        omega

end Agg343
end

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1_H3_R1.H2 :=
  Agg343.boundary
