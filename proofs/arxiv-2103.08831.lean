import OMAStatements.S_arxiv_2103_08831

/-!
An independent Lean proof of the known regular triangle-saturation theorem.
Craig Timmons, Regular saturated graphs and sum-free sets, Theorem 3.2,
Discrete Mathematics 345(1) (2022), 112659,
DOI 10.1016/j.disc.2021.112659 (refereed), arXiv:2103.08831v1.

The cyclic connection sets for orders 3k and 3k+1 agree with the published
construction, credited there to Ishay Haviv and Dan Levy, Symmetric complete
sum-free sets in cyclic groups, Israel J. Math. 227 (2018), 931--956,
DOI 10.1007/s11856-018-1754-5 (refereed). Their properties are proved here
directly by natural-number inequalities and explicit sum representations.
The order 3k+2 construction uses representatives congruent to 1 modulo 3.
All Lean code and arithmetic witnesses in this file were written by d8.
Exact statement formalization: @marcusbuffett, PR #88295.
This formalization makes no claim of a new mathematical result.
-/

namespace SaturatedCayley

open OMA.S_arxiv_2103_08831

variable {n : ℕ}

def lift (U : Finset ℕ) : Finset (ZMod n) := U.image (fun a : ℕ => (a : ZMod n))

lemma mem_lift [NeZero n] (U : Finset ℕ) (hU : ∀ a ∈ U, a < n) (x : ZMod n) :
    x ∈ lift U ↔ x.val ∈ U := by
  constructor
  · intro h
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp h
    have hv : a = x.val := by
      have hv := congrArg ZMod.val hax
      simpa only [ZMod.val_natCast_of_lt (hU a ha)] using hv
    simpa only [← hv] using ha
  · intro hx
    exact Finset.mem_image.mpr ⟨x.val, hx, ZMod.natCast_zmod_val x⟩

lemma card_lift [NeZero n] (U : Finset ℕ) (hU : ∀ a ∈ U, a < n) :
    (lift U : Finset (ZMod n)).card = U.card := by
  unfold lift
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hv := congrArg ZMod.val hab
  simpa only [ZMod.val_natCast_of_lt (hU a ha), ZMod.val_natCast_of_lt (hU b hb)] using hv

def Cay [NeZero n] (S : Finset (ZMod n)) (h0 : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) : SimpleGraph (ZMod n) where
  Adj x y := y - x ∈ S
  symm := ⟨by
    intro x y h
    simpa only [neg_sub] using hneg (y-x) h⟩
  loopless := ⟨by intro x h; apply h0; simpa only [sub_self] using h⟩

instance [NeZero n] (S : Finset (ZMod n)) (h0 : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) : DecidableRel (Cay S h0 hneg).Adj :=
  fun x y => inferInstanceAs (Decidable (y-x ∈ S))

lemma regular_saturated_of_set [NeZero n] (S : Finset (ZMod n)) (d : ℕ)
    (hcard : S.card = d) (h0 : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S)
    (hsf : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S)
    (hcomplete : ∀ x : ZMod n, x ≠ 0 → x ∉ S → ∃ a ∈ S, ∃ b ∈ S, a+b=x) :
    RegularSaturated n d := by
  refine ⟨Cay S h0 hneg, inferInstance, ?_, ?_, ?_⟩
  · intro x
    have he : (Finset.univ.filter fun y => (Cay S h0 hneg).Adj x y) =
        S.image (fun s => x+s) := by
      ext y
      constructor
      · intro hy
        refine Finset.mem_image.mpr ⟨y-x, (Finset.mem_filter.mp hy).2, ?_⟩
        abel
      · intro hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Cay, add_sub_cancel_left] using hs⟩
    rw [he, Finset.card_image_of_injective S (fun _ _ h => add_left_cancel h), hcard]
  · intro x y z hxy hyz hxz
    apply hsf (y-x) hxy (z-y) hyz
    have he : (y-x)+(z-y)=z-x := by abel
    change z-x ∈ S at hxz
    simpa only [he] using hxz
  · intro x y hxy hnon
    have hd : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
    obtain ⟨a, ha, b, hb, hab⟩ := hcomplete (y-x) hd hnon
    refine ⟨x+a, ?_, ?_⟩
    · change x+a-x ∈ S
      simpa only [add_sub_cancel_left] using ha
    · change x+a-y ∈ S
      have he : x+a-y = -b := by
        calc
          x+a-y = a-(y-x) := by abel
          _ = a-(a+b) := by rw [hab]
          _ = -b := by abel
      rw [he]
      exact hneg b hb

lemma add_val_cases [NeZero n] (a b : ZMod n) :
    a.val+b.val = (a+b).val ∨ a.val+b.val = (a+b).val+n := by
  by_cases h : a.val+b.val < n
  · exact Or.inl (ZMod.val_add_of_lt h).symm
  · exact Or.inr (ZMod.val_add_val_of_le (Nat.le_of_not_gt h))

lemma cast_sum [NeZero n] (A B : ℕ) (x : ZMod n)
    (h : A+B=x.val ∨ A+B=n+x.val) : (A : ZMod n)+(B : ZMod n)=x := by
  rw [← Nat.cast_add]
  rcases h with h | h
  · rw [h, ZMod.natCast_zmod_val]
  · rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]

lemma rep_of_nat [NeZero n] (U : Finset ℕ) (x : ZMod n) (A B : ℕ)
    (ha : A ∈ U) (hb : B ∈ U) (hab : A+B=x.val ∨ A+B=n+x.val) :
    ∃ a ∈ (lift U : Finset (ZMod n)), ∃ b ∈ lift U, a+b=x := by
  exact ⟨A, Finset.mem_image_of_mem _ ha, B, Finset.mem_image_of_mem _ hb, cast_sum A B x hab⟩

lemma complete_of_half [NeZero n] (S : Finset (ZMod n))
    (hneg : ∀ s ∈ S, -s ∈ S)
    (hhalf : ∀ x : ZMod n, x ≠ 0 → x ∉ S → 2*x.val ≤ n →
      ∃ a ∈ S, ∃ b ∈ S, a+b=x) :
    ∀ x : ZMod n, x ≠ 0 → x ∉ S → ∃ a ∈ S, ∃ b ∈ S, a+b=x := by
  intro x hx hn
  by_cases hh : 2*x.val ≤ n
  · exact hhalf x hx hn hh
  · have hnot : -x ∉ S := by
      intro h
      apply hn
      simpa only [neg_neg] using hneg (-x) h
    have hv : (-x).val=n-x.val := by rw [ZMod.neg_val, if_neg hx]
    have hp := ZMod.val_pos.mpr hx
    have hlt := ZMod.val_lt x
    obtain ⟨a, ha, b, hb, hab⟩ := hhalf (-x) (neg_ne_zero.mpr hx) hnot (by rw [hv]; omega)
    refine ⟨-a, hneg a ha, -b, hneg b hb, ?_⟩
    calc
      -a + -b = -(a+b) := by abel
      _ = -(-x) := by rw [hab]
      _ = x := neg_neg x

def U0 (k : ℕ) : Finset ℕ :=
  (((Finset.Icc (k+1) (2*k-1)).erase (k+2)).erase (2*k-2)) ∪ {k-1,2*k+1}

def U1 (k : ℕ) : Finset ℕ := (Finset.Icc (k+2) (2*k-1)) ∪ {k,2*k+1}

def U2 (k : ℕ) : Finset ℕ := (Finset.range (k+1)).image (fun j => 1+3*j)

lemma mem_U0 (k a : ℕ) : a ∈ U0 k ↔ a=k-1 ∨ a=2*k+1 ∨
    (k+1 ≤ a ∧ a ≤ 2*k-1 ∧ a ≠ k+2 ∧ a ≠ 2*k-2) := by
  simp only [U0, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  omega

lemma mem_U1 (k a : ℕ) : a ∈ U1 k ↔ a=k ∨ a=2*k+1 ∨ (k+2 ≤ a ∧ a ≤ 2*k-1) := by
  simp only [U1, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma mem_U2 (k a : ℕ) : a ∈ U2 k ↔ a ≤ 3*k+1 ∧ a%3=1 := by
  simp only [U2, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨ha, hm⟩
    exact ⟨a/3, by omega, by omega⟩

lemma bound_U0 (k : ℕ) (hk : 7 ≤ k) : ∀ a ∈ U0 k, a < 3*k := by
  intro a ha
  rw [mem_U0] at ha
  omega

lemma bound_U1 (k : ℕ) (hk : 4 ≤ k) : ∀ a ∈ U1 k, a < 3*k+1 := by
  intro a ha
  rw [mem_U1] at ha
  omega

lemma bound_U2 (k : ℕ) : ∀ a ∈ U2 k, a < 3*k+2 := by
  intro a ha
  rw [mem_U2] at ha
  omega

lemma card_U0 (k : ℕ) (hk : 7 ≤ k) : (U0 k).card=k-1 := by
  have h1 : k+2 ∈ Finset.Icc (k+1) (2*k-1) := by simp only [Finset.mem_Icc]; omega
  have h2 : 2*k-2 ∈ (Finset.Icc (k+1) (2*k-1)).erase (k+2) := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hd : Disjoint (((Finset.Icc (k+1) (2*k-1)).erase (k+2)).erase (2*k-2))
      ({k-1,2*k+1} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_erase, Finset.mem_Icc] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have hp : ({k-1,2*k+1} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  rw [U0, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem h2,
    Finset.card_erase_of_mem h1, Nat.card_Icc, hp]
  omega

lemma card_U1 (k : ℕ) (hk : 4 ≤ k) : (U1 k).card=k := by
  have hd : Disjoint (Finset.Icc (k+2) (2*k-1)) ({k,2*k+1} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have hp : ({k,2*k+1} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  rw [U1, Finset.card_union_of_disjoint hd, Nat.card_Icc, hp]
  omega

lemma card_U2 (k : ℕ) : (U2 k).card=k+1 := by
  rw [U2, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]


lemma regular_saturated_of_nat [NeZero n] (U : Finset ℕ) (d : ℕ)
    (hU : ∀ a ∈ U, a < n) (hcard : U.card=d) (h0 : 0 ∉ U)
    (hneg : ∀ a ∈ U, n-a ∈ U)
    (hsf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a+b ≠ c ∧ a+b ≠ c+n)
    (hhalf : ∀ t : ℕ, 0 < t → t < n → t ∉ U → 2*t ≤ n →
      ∃ a ∈ U, ∃ b ∈ U, a+b=t ∨ a+b=n+t) : RegularSaturated n d := by
  have hZ0 : (0 : ZMod n) ∉ lift U := by
    rw [mem_lift U hU]
    simpa only [ZMod.val_zero] using h0
  have hZneg : ∀ s ∈ (lift U : Finset (ZMod n)), -s ∈ lift U := by
    intro s hs
    rw [mem_lift U hU] at hs ⊢
    have hs0 : s ≠ 0 := by intro h; subst s; exact hZ0 ((mem_lift U hU 0).mpr hs)
    rw [ZMod.neg_val, if_neg hs0]
    exact hneg s.val hs
  apply regular_saturated_of_set (lift U) d ((card_lift U hU).trans hcard) hZ0 hZneg
  · intro a ha b hb hc
    have ha' := (mem_lift U hU a).mp ha
    have hb' := (mem_lift U hU b).mp hb
    have hc' := (mem_lift U hU (a+b)).mp hc
    have H := hsf a.val ha' b.val hb' (a+b).val hc'
    rcases add_val_cases a b with h | h
    · exact H.1 h
    · exact H.2 h
  · apply complete_of_half _ hZneg
    intro x hx hnot hh
    have hn : x.val ∉ U := by simpa only [← mem_lift U hU] using hnot
    obtain ⟨a, ha, b, hb, hab⟩ := hhalf x.val (ZMod.val_pos.mpr hx) (ZMod.val_lt x) hn hh
    exact rep_of_nat U x a b ha hb hab

lemma zero_U0 (k : ℕ) (hk : 7 ≤ k) : 0 ∉ U0 k := by
  rw [mem_U0]
  omega

lemma neg_U0 (k : ℕ) (hk : 7 ≤ k) : ∀ a ∈ U0 k, 3*k-a ∈ U0 k := by
  intro a ha
  rw [mem_U0] at ha ⊢
  omega

lemma sf_U0 (k : ℕ) (hk : 7 ≤ k) :
    ∀ a ∈ U0 k, ∀ b ∈ U0 k, ∀ c ∈ U0 k, a+b ≠ c ∧ a+b ≠ c+3*k := by
  intro a ha b hb c hc
  rw [mem_U0] at ha hb hc
  constructor <;> omega

lemma half_U0 (k : ℕ) (hk : 7 ≤ k) :
    ∀ t : ℕ, 0<t → t<3*k → t ∉ U0 k → 2*t ≤ 3*k →
      ∃ a ∈ U0 k, ∃ b ∈ U0 k, a+b=t ∨ a+b=3*k+t := by
  intro t ht hlt hn hh
  rw [mem_U0] at hn
  by_cases h1 : t=1
  · refine ⟨2*k-3, ?_, k+4, ?_, Or.inr ?_⟩
    · rw [mem_U0]; omega
    · rw [mem_U0]; omega
    · omega
  by_cases h3 : t=3
  · refine ⟨2*k-1, ?_, k+4, ?_, Or.inr ?_⟩
    · rw [mem_U0]; omega
    · rw [mem_U0]; omega
    · omega
  by_cases he : t=k+2
  · refine ⟨2*k+1, ?_, 2*k+1, ?_, Or.inr ?_⟩
    · rw [mem_U0]; omega
    · rw [mem_U0]; omega
    · omega
  by_cases he : t=k
  · refine ⟨2*k+1, ?_, 2*k-1, ?_, Or.inr ?_⟩
    · rw [mem_U0]; omega
    · rw [mem_U0]; omega
    · omega
  · refine ⟨2*k+1, ?_, k+t-1, ?_, Or.inr ?_⟩
    · rw [mem_U0]; omega
    · rw [mem_U0]; omega
    · omega

lemma zero_U1 (k : ℕ) (hk : 4 ≤ k) : 0 ∉ U1 k := by
  rw [mem_U1]
  omega

lemma neg_U1 (k : ℕ) (hk : 4 ≤ k) : ∀ a ∈ U1 k, 3*k+1-a ∈ U1 k := by
  intro a ha
  rw [mem_U1] at ha ⊢
  omega

lemma sf_U1 (k : ℕ) (hk : 4 ≤ k) :
    ∀ a ∈ U1 k, ∀ b ∈ U1 k, ∀ c ∈ U1 k, a+b ≠ c ∧ a+b ≠ c+(3*k+1) := by
  intro a ha b hb c hc
  rw [mem_U1] at ha hb hc
  constructor <;> omega

lemma half_U1 (k : ℕ) (hk : 4 ≤ k) :
    ∀ t : ℕ, 0<t → t<3*k+1 → t ∉ U1 k → 2*t ≤ 3*k+1 →
      ∃ a ∈ U1 k, ∃ b ∈ U1 k, a+b=t ∨ a+b=3*k+1+t := by
  intro t ht hlt hn hh
  rw [mem_U1] at hn
  by_cases h1 : t=1
  · refine ⟨2*k-1, ?_, k+3, ?_, Or.inr ?_⟩
    · rw [mem_U1]; omega
    · rw [mem_U1]; omega
    · omega
  by_cases he : t=k+1
  · refine ⟨2*k+1, ?_, 2*k+1, ?_, Or.inr ?_⟩
    · rw [mem_U1]; omega
    · rw [mem_U1]; omega
    · omega
  · refine ⟨2*k+1, ?_, k+t, ?_, Or.inr ?_⟩
    · rw [mem_U1]; omega
    · rw [mem_U1]; omega
    · omega

lemma zero_U2 (k : ℕ) : 0 ∉ U2 k := by
  simp only [mem_U2]
  omega

lemma neg_U2 (k : ℕ) : ∀ a ∈ U2 k, 3*k+2-a ∈ U2 k := by
  intro a ha
  rw [mem_U2] at ha ⊢
  omega

lemma sf_U2 (k : ℕ) :
    ∀ a ∈ U2 k, ∀ b ∈ U2 k, ∀ c ∈ U2 k, a+b ≠ c ∧ a+b ≠ c+(3*k+2) := by
  intro a ha b hb c hc
  rw [mem_U2] at ha hb hc
  constructor <;> omega

lemma half_U2 (k : ℕ) :
    ∀ t : ℕ, 0<t → t<3*k+2 → t ∉ U2 k → 2*t ≤ 3*k+2 →
      ∃ a ∈ U2 k, ∃ b ∈ U2 k, a+b=t ∨ a+b=3*k+2+t := by
  intro t ht hlt hn hh
  rw [mem_U2] at hn
  by_cases hm : t%3=2
  · refine ⟨1, ?_, t-1, ?_, Or.inl ?_⟩
    · rw [mem_U2]; omega
    · rw [mem_U2]; omega
    · omega
  · refine ⟨3*k+1, ?_, t+1, ?_, Or.inr ?_⟩
    · rw [mem_U2]; omega
    · rw [mem_U2]; omega
    · omega

lemma regular0 (k : ℕ) (hk : 7 ≤ k) [NeZero (3*k)] :
    RegularSaturated (3*k) (k-1) :=
  regular_saturated_of_nat (U0 k) (k-1) (bound_U0 k hk) (card_U0 k hk)
    (zero_U0 k hk) (neg_U0 k hk) (sf_U0 k hk) (half_U0 k hk)

lemma regular1 (k : ℕ) (hk : 4 ≤ k) [NeZero (3*k+1)] :
    RegularSaturated (3*k+1) k :=
  regular_saturated_of_nat (U1 k) k (bound_U1 k hk) (card_U1 k hk)
    (zero_U1 k hk) (neg_U1 k hk) (sf_U1 k hk) (half_U1 k hk)

lemma regular2 (k : ℕ) [NeZero (3*k+2)] : RegularSaturated (3*k+2) (k+1) :=
  regular_saturated_of_nat (U2 k) (k+1) (bound_U2 k) (card_U2 k)
    (zero_U2 k) (neg_U2 k) (sf_U2 k) (half_U2 k)

end SaturatedCayley


namespace SaturatedCayley

open OMA.S_arxiv_2103_08831

def PetersenEdges : Finset (ℕ × ℕ) :=
  {(0,1),(1,2),(2,3),(3,4),(0,4), (0,5),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(6,9),(6,8),(5,8)}

def PetersenAdj (x y : ZMod 10) : Prop :=
  (min x.val y.val, max x.val y.val) ∈ PetersenEdges

instance : DecidableRel PetersenAdj := fun x y =>
  inferInstanceAs (Decidable ((min x.val y.val, max x.val y.val) ∈ PetersenEdges))

def Petersen : SimpleGraph (ZMod 10) where
  Adj := PetersenAdj
  symm := ⟨by intro x y h; simpa only [PetersenAdj, min_comm, max_comm] using h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Petersen.Adj := fun x y => inferInstanceAs (Decidable (PetersenAdj x y))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma regular10 : RegularSaturated 10 3 := by
  refine ⟨Petersen, inferInstance, ?_, ?_, ?_⟩
  · change ∀ x : ZMod 10, (Finset.univ.filter (PetersenAdj x)).card = 3
    decide
  · change ∀ x y z : ZMod 10, PetersenAdj x y → PetersenAdj y z → ¬ PetersenAdj x z
    decide
  · change ∀ x y : ZMod 10, x ≠ y → ¬ PetersenAdj x y →
      ∃ z, PetersenAdj x z ∧ PetersenAdj y z
    decide

lemma regular_large (n : ℕ) [NeZero n] (hn : 20 ≤ n) :
    RegularSaturated n (n/3+n%3-1) := by
  generalize hkdef : n/3=k
  have hm : n%3 < 3 := Nat.mod_lt n (by decide)
  have hd : n=3*k+n%3 := by omega
  have hc : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hc with hc | hc | hc
  · have hnk : n=3*k := by omega
    have hk : 7 ≤ k := by omega
    have hdegree : k+n%3-1=k-1 := by omega
    rw [hdegree]
    subst n
    exact regular0 k hk
  · have hnk : n=3*k+1 := by omega
    have hk : 4 ≤ k := by omega
    have hdegree : k+n%3-1=k := by omega
    rw [hdegree]
    subst n
    exact regular1 k hk
  · have hnk : n=3*k+2 := by omega
    have hdegree : k+n%3-1=k+1 := by omega
    rw [hdegree]
    subst n
    exact regular2 k

lemma all_orders : ∀ n : ℕ, ∀ [NeZero n],
    (20 ≤ n ∨ n ∈ ({5,8,10,11,13,14,16,17} : Finset ℕ)) →
    RegularSaturated n (n/3+n%3-1) := by
  intro n inst hn
  rcases hn with hn | hn
  · exact regular_large n hn
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact regular2 1
    · exact regular2 2
    · exact regular10
    · exact regular2 3
    · exact regular1 4 (by decide)
    · exact regular2 4
    · exact regular1 5 (by decide)
    · exact regular2 5

end SaturatedCayley

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_08831.main :=
  SaturatedCayley.all_orders
