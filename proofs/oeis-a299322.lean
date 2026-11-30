import OMAStatements.S_oeis_a299322

-- Problem: oeis-a299322
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a299322.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A299322

open OMA.S_oeis_a299322

def early : List (List ℕ) :=
  [[], [2], [3], [2, 2], [2, 3], [3, 2], [2, 2, 2], [3, 3],
   [3, 2, 2], [2, 2, 3], [2, 3, 2], [3, 2, 3], [3, 3, 2]]

def words (i : ℕ) : List ℕ :=
  if h : i < 13 then early.getD i []
  else (if i % 2 = 1 then 2 else 3) :: words ((i - 1) / 2)
termination_by i
decreasing_by omega

theorem earlyWord {i : ℕ} (hi : i < 13) : words i = early.getD i [] := by
  rw [words, dif_pos hi]

theorem leftWord {k : ℕ} (hk : 6 ≤ k) : words (2*k+1) = 2 :: words k := by
  rw [words, dif_neg (by omega)]
  rw [if_pos (by omega), show (2*k+1-1) / 2 = k by omega]

theorem rightWord {k : ℕ} (hk : 6 ≤ k) : words (2*k+2) = 3 :: words k := by
  rw [words, dif_neg (by omega)]
  rw [if_neg (by omega), show (2*k+2-1) / 2 = k by omega]

theorem splitIndex {i : ℕ} (hi : 13 ≤ i) :
    ∃ k, 6 ≤ k ∧ k < i ∧ (i = 2*k+1 ∨ i = 2*k+2) := by
  exact ⟨(i-1)/2, by omega, by omega, by omega⟩

theorem towerCons {t : List ℕ} (ht : IsTower t) {b : ℕ} (hb : b = 2 ∨ b = 3) :
    IsTower (b :: t) := by
  exact ⟨List.cons_ne_nil _ _, fun x hx => (List.mem_cons.mp hx).elim
    (fun h => h ▸ hb) (ht.2 x)⟩

theorem wordTower {i : ℕ} (hi : 0 < i) : IsTower (words i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < 13
    · rw [earlyWord hs]
      interval_cases i <;> simp [early, List.getD, IsTower] at *
    · obtain ⟨k, hk, hki, h | h⟩ := splitIndex (by omega : 13 ≤ i)
      · rw [h, leftWord hk]
        exact towerCons (ih k hki (by omega)) (Or.inl rfl)
      · rw [h, rightWord hk]
        exact towerCons (ih k hki (by omega)) (Or.inr rfl)

theorem consVal (b : ℕ) (t : List ℕ) : val (b::t) = b ^ val t := by
  cases t <;> simp [val]

def v (i : ℕ) := val (words i)

theorem vLeft {k : ℕ} (hk : 6 ≤ k) : v (2*k+1) = 2 ^ v k := by
  simp [v, leftWord hk, consVal]

theorem vRight {k : ℕ} (hk : 6 ≤ k) : v (2*k+2) = 3 ^ v k := by
  simp [v, rightWord hk, consVal]

theorem threeV {i : ℕ} (hi : 2 ≤ i) : 3 ≤ v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < 13
    · rw [v, earlyWord hs]
      interval_cases i <;> decide
    · obtain ⟨k, hk, hki, h | h⟩ := splitIndex (by omega : 13 ≤ i)
      · rw [h, vLeft hk]
        exact le_trans (by decide : 3 ≤ 2^3)
          (Nat.pow_le_pow_right (by decide) (ih k hki (by omega)))
      · rw [h, vRight hk]
        exact le_trans (by decide : 3 ≤ 3^3)
          (Nat.pow_le_pow_right (by decide) (ih k hki (by omega)))

theorem powRatio (a b e m : ℕ) (hab : a ≤ b) (base : 2*a^m ≤ b^m)
    (hm : m ≤ e) : 2*a^e ≤ b^e := by
  induction e, hm using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih hab

theorem earlyGap {i : ℕ} (lo : 7 ≤ i) (hi : i < 15) : 2*v i ≤ v (i+1) := by
  have small (j : ℕ) (hj : j < 13) : v j = val (early.getD j []) := by
    rw [v, earlyWord hj]
  have e13 : v 13 = 2 ^ v 6 := vLeft (k := 6) (by decide)
  have e14 : v 14 = 3 ^ v 6 := vRight (k := 6) (by decide)
  have e15 : v 15 = 2 ^ v 7 := vLeft (k := 7) (by decide)
  interval_cases i <;> norm_num <;>
    simp only [e13, e14, e15, small _ (by decide : 6 < 13), small _ (by decide : 7 < 13),
      small _ (by decide : 8 < 13), small _ (by decide : 9 < 13),
      small _ (by decide : 10 < 13), small _ (by decide : 11 < 13),
      small _ (by decide : 12 < 13)] <;> decide

theorem wordGap {i : ℕ} (lo : 7 ≤ i) : 2*v i ≤ v (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < 15
    · exact earlyGap lo hs
    obtain ⟨k, hk, hki, h | h⟩ := splitIndex (by omega : 13 ≤ i)
    · rw [h, vLeft hk, show 2*k+1+1 = 2*k+2 by omega, vRight hk]
      exact powRatio 2 3 _ 2 (by decide) (by decide) (by have := threeV (i := k) (by omega); omega)
    · have hnext : 2*k+2+1 = 2*(k+1)+1 := by omega
      rw [h, vRight hk, hnext, vLeft (by omega)]
      have hpow : 2 * 3^(v k) ≤ 4^(v k) :=
        powRatio 3 4 _ 3 (by decide) (by decide) (threeV (by omega))
      calc
        _ ≤ 4^(v k) := hpow
        _ = 2^(2*v k) := (pow_mul (2 : ℕ) 2 (v k)).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (ih k hki (by omega))

theorem vStrict : StrictMono v := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i < 7
  · change val (words i) < val (words (i+1))
    rw [earlyWord (by omega), earlyWord (by omega)]
    interval_cases i <;> decide
  · have := wordGap (i := i) (by omega)
    have := threeV (i := i) (by omega)
    omega

theorem smallChild {b i : ℕ} (hb : b = 2 ∨ b = 3) (hi : i < 6) :
    ∃ j, words j = b :: words i := by
  let j := (if b = 2 then [1, 3, 4, 6, 9, 10] else [2, 5, 7, 8, 11, 12]).getD i 0
  have hj : j < 13 := by
    dsimp only [j]
    interval_cases i <;> rcases hb with rfl | rfl <;> decide
  refine ⟨j, ?_⟩
  rw [earlyWord hj, earlyWord (by omega)]
  dsimp only [j]
  interval_cases i <;> rcases hb with rfl | rfl <;> decide

theorem everyWord (t : List ℕ) (ht : ∀ b ∈ t, b = 2 ∨ b = 3) : ∃ i, words i = t := by
  induction t with
  | nil => exact ⟨0, by rw [earlyWord (by decide)]; rfl⟩
  | cons b t ih =>
    have hb := ht b List.mem_cons_self
    obtain ⟨i, rfl⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    by_cases hi : i < 6
    · exact smallChild hb hi
    · rcases hb with rfl | rfl
      · exact ⟨2*i+1, leftWord (by omega)⟩
      · exact ⟨2*i+2, rightWord (by omega)⟩

theorem allWords {t : List ℕ} (ht : IsTower t) : ∃ i, 0 < i ∧ words i = t := by
  obtain ⟨i, hi⟩ := everyWord t ht.2
  refine ⟨i, ?_, hi⟩
  by_contra! h
  have e : i = 0 := by omega
  subst i
  rw [earlyWord (by decide)] at hi
  exact ht.1 hi.symm

theorem wordRank (i : ℕ) : rank (words i) = i := by
  have equiv : {s : List ℕ | IsTower s ∧ val s ≤ val (words i)} = words '' Set.Ioc 0 i := by
    ext s
    constructor
    · rintro ⟨ht, hs⟩
      obtain ⟨j, hj, rfl⟩ := allWords ht
      exact ⟨j, ⟨hj, vStrict.le_iff_le.mp hs⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
      exact ⟨wordTower hj, vStrict.monotone hji⟩
  have inj : Function.Injective words := fun _ _ h => vStrict.injective (congrArg val h)
  rw [rank, equiv, Set.ncard_image_of_injective _ inj, Set.ncard_Ioc_nat, Nat.sub_zero]

theorem rankStep {t : List ℕ} (ht : IsTower t) (h : 16 ≤ val t) (b : ℕ)
    (hb : b = 2 ∨ b = 3) : rank (b :: t) = 2 * rank t + (b-1) := by
  obtain ⟨i, _, rfl⟩ := allWords ht
  have v6 : v 6 = 16 := by rw [v, earlyWord (by decide)]; decide
  have hi : 6 ≤ i := vStrict.le_iff_le.mp (show v 6 ≤ v i by rw [v6]; exact h)
  rcases hb with rfl | rfl
  · rw [← leftWord hi, wordRank, wordRank]
  · rw [← rightWord hi, wordRank, wordRank]

theorem baseRanks : rank [2] = 1 ∧ rank [3] = 2 ∧ rank [2,3] = 4 ∧ rank [3,2] = 5 ∧
    rank [2,3,2] = 10 ∧ rank [3,2,3] = 11 := by
  have small (i : ℕ) (hi : i < 13) : rank (early.getD i []) = i := by
    rw [← earlyWord hi, wordRank]
  exact ⟨small 1 (by decide), small 2 (by decide), small 4 (by decide),
    small 5 (by decide), small 10 (by decide), small 11 (by decide)⟩

end A299322

namespace A299322

open OMA.S_oeis_a299322
open PowerSeries

def ascend (b : ℕ) : ℕ → List ℕ
  | 0 => [b]
  | n+1 => (5 - (ascend b n).headD 0) :: ascend b n

theorem ascend_head {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) :
    (ascend b n).headD 0 = if n % 2 = 0 then b else 5-b := by
  induction n with
  | zero => simp [ascend]
  | succ n ih =>
    simp only [ascend, List.headD_cons, ih]
    split_ifs <;> omega

theorem ascend_tower {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) : IsTower (ascend b n) := by
  induction n with
  | zero => simpa [ascend, IsTower] using hb
  | succ n ih =>
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h, ascend_head hb]
      split_ifs <;> omega
    · exact ih.2 _ h

theorem alt_cons {x y : ℕ} {r : List ℕ} :
    Alternating (x :: y :: r) ↔ x ≠ y ∧ Alternating (y :: r) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), ?_⟩
    intro i hi
    simpa [List.getD] using h (i+1) (by simpa using hi)
  · rintro ⟨h, hr⟩ (_ | i) hi
    · simpa using h
    · simpa [List.getD] using hr i (by simpa using hi)

theorem ascend_alt {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) : Alternating (ascend b n) := by
  induction n with
  | zero => simp [Alternating, ascend]
  | succ n ih =>
    have hh := ascend_head hb n
    have hn := (ascend_tower hb n).1
    unfold ascend
    cases he : ascend b n with
    | nil => exact (hn he).elim
    | cons y r =>
      apply alt_cons.mpr
      rw [he] at ih hh
      simp only [List.headD_cons] at hh ⊢
      refine ⟨?_, ih⟩
      split_ifs at hh <;> omega

theorem ascend_all {t : List ℕ} (ht : IsTower t) (ha : Alternating t) :
    ∃ b n, (b = 2 ∨ b = 3) ∧ ascend b n = t := by
  induction t with
  | nil => exact (ht.1 rfl).elim
  | cons x t ih =>
    have hx := ht.2 x (by simp)
    cases t with
    | nil => exact ⟨x, 0, hx, rfl⟩
    | cons y r =>
      have hy := ht.2 y (by simp)
      obtain ⟨hne, hat⟩ := alt_cons.mp ha
      obtain ⟨b,n,hb,he⟩ := ih ⟨by simp, fun j hj => ht.2 j (by simp [hj])⟩ hat
      refine ⟨b,n+1,hb,?_⟩
      simp only [ascend, he, List.headD_cons, List.cons.injEq, and_true]
      omega

theorem ascend_value {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) : 16 ≤ val (ascend b (n+2)) := by
  induction n with
  | zero => rcases hb with rfl | rfl <;> decide
  | succ n ih =>
    have hbase : 2 ≤ 5 - (ascend b (n+2)).headD 0 := by
      rw [ascend_head hb]; split_ifs <;> omega
    have hn := (ascend_tower hb (n+2)).1
    change 16 ≤ val ((5 - (ascend b (n+2)).headD 0) :: ascend b (n+2))
    cases he : ascend b (n+2) with
    | nil => exact (hn he).elim
    | cons x t =>
      rw [he] at ih hbase
      exact (show 16 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ val (x :: t))).trans (Nat.pow_le_pow_left hbase _))

noncomputable def pairRank (b n : ℕ) := rank (ascend b (n+2))

def hereStep := ∀ {t : List ℕ}, IsTower t → 16 ≤ val t → ∀ b : ℕ, (b=2 ∨ b=3) →
  rank (b :: t) = 2 * rank t + (b-1)

def hereBase := rank [2] = 1 ∧ rank [3] = 2 ∧ rank [2,3] = 4 ∧ rank [3,2] = 5 ∧
  rank [2,3,2] = 10 ∧ rank [3,2,3] = 11

theorem pair_step (h : hereStep) {b : ℕ} (hb : b=2 ∨ b=3) (n : ℕ) :
    pairRank b (n+1) = 2 * pairRank b n + (if n%2=0 then 4-b else b-1) := by
  change rank ((5 - (ascend b (n+2)).headD 0) :: ascend b (n+2)) = _
  rw [h (ascend_tower hb _) (ascend_value hb _) _ (by rw [ascend_head hb]; split_ifs <;> omega)]
  unfold pairRank
  rw [ascend_head hb]
  split_ifs <;> omega

noncomputable def byRank : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | k+4 => if k%2=0 then pairRank 2 (k/2) else pairRank 3 (k/2)

theorem rank_even (n : ℕ) : byRank (2*n+4) = pairRank 2 n := by
  rw [byRank, if_pos (by omega), show 2*n/2=n by omega]

theorem rank_odd (n : ℕ) : byRank (2*n+1+4) = pairRank 3 n := by
  rw [byRank, if_neg (by omega), show (2*n+1)/2=n by omega]

theorem pair_init (h : hereBase) : pairRank 2 0 = 10 ∧ pairRank 3 0 = 11 := by
  exact h.2.2.2.2

theorem pairs_order (hs : hereStep) (hb : hereBase) (n : ℕ) :
    pairRank 2 n < pairRank 3 n ∧ pairRank 3 n < pairRank 2 (n+1) := by
  obtain ⟨h₂,h₃⟩ := pair_init hb
  induction n with
  | zero =>
    rw [pair_step hs (Or.inl rfl), h₂, h₃]
    decide
  | succ n ih =>
    have ha := pair_step hs (b:=2) (Or.inl rfl) n
    have hc := pair_step hs (b:=3) (Or.inr rfl) n
    have hd := pair_step hs (b:=2) (Or.inl rfl) (n+1)
    split_ifs at * <;> omega

theorem byRank_strict (hs : hereStep) (hb : hereBase) : StrictMono byRank := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨h₂,h₃⟩ := pair_init hb
  rcases j with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · change 5 < pairRank 2 0
    omega
  · change byRank (k+4) < byRank (k+1+4)
    obtain ⟨h₁,h₂'⟩ := pairs_order hs hb (k/2)
    by_cases h : k%2=0
    · rwa [show k+4=2*(k/2)+4 by omega, show k+1+4=2*(k/2)+1+4 by omega, rank_even, rank_odd]
    · rwa [show k+4=2*(k/2)+1+4 by omega, show k+1+4=2*(k/2+1)+4 by omega, rank_odd, rank_even]

def goodRank (r : ℕ) : Prop := ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r

theorem range_good (hb : hereBase) : Set.range byRank = Set.ofPred goodRank := by
  ext r
  change (∃ n, byRank n = r) ↔ ∃ t, IsTower t ∧ Alternating t ∧ rank t = r
  obtain ⟨h₂,h₃,h₂₃,h₃₂,_,_⟩ := hb
  constructor
  · rintro ⟨n,rfl⟩
    have witness (b n : ℕ) (h : b=2 ∨ b=3) : goodRank (rank (ascend b n)) :=
      ⟨_, ascend_tower h _, ascend_alt h _, rfl⟩
    change goodRank (byRank n)
    rcases n with _ | _ | _ | _ | k
    · change goodRank 1
      rw [← h₂]
      exact witness 2 0 (Or.inl rfl)
    · change goodRank 2
      rw [← h₃]
      exact witness 3 0 (Or.inr rfl)
    · change goodRank 4
      rw [← h₂₃]
      exact witness 3 1 (Or.inr rfl)
    · change goodRank 5
      rw [← h₃₂]
      exact witness 2 1 (Or.inl rfl)
    · rw [byRank]
      split
      · exact witness 2 _ (Or.inl rfl)
      · exact witness 3 _ (Or.inr rfl)
  · rintro ⟨t,ht,ha,rfl⟩
    obtain ⟨_,n,(rfl|rfl),rfl⟩ := ascend_all ht ha
    · rcases n with _ | _ | k
      · exact ⟨0,h₂.symm⟩
      · exact ⟨3,h₃₂.symm⟩
      · exact ⟨2*k+4,rank_even k⟩
    · rcases n with _ | _ | k
      · exact ⟨1,h₃.symm⟩
      · exact ⟨2,h₂₃.symm⟩
      · exact ⟨2*k+1+4,rank_odd k⟩

theorem a_byRank (hs : hereStep) (hb : hereBase) (n : ℕ) : a (n+1) = byRank n := by
  have hmono := byRank_strict hs hb
  have hr := range_good hb
  have hinf : (Set.ofPred goodRank).Infinite := hr ▸ Set.infinite_range_of_injective hmono.injective
  have hdom (k : ℕ) : ∀ hf : (Set.ofPred goodRank).Finite, k < hf.toFinset.card :=
    fun hf => (hinf hf).elim
  have hn := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=goodRank) byRank
    (by rintro y hy; rw [← hr] at hy; obtain ⟨k,rfl⟩ := hy; exact ⟨_, hdom k, rfl⟩)
    (by intro k _; rw [← hr]; exact Set.mem_range_self k)
    (hmono.strictMonoOn _) (hdom n)
  change Nat.nth goodRank n = byRank n
  exact hn.symm

theorem stride (hs : hereStep) (hb : hereBase) (n : ℕ) (hn : 5 ≤ n) :
    a (n+2) = 2*a n + (if n%4 ≤ 1 then 2 else 1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
  rw [show k+5+2=k+6+1 by omega, show k+5=k+4+1 by omega, a_byRank hs hb, a_byRank hs hb]
  have hu := pair_step hs (b:=2) (Or.inl rfl) (k/2)
  have hv := pair_step hs (b:=3) (Or.inr rfl) (k/2)
  by_cases he : k%2=0
  · rw [show k+6=2*(k/2+1)+4 by omega, show k+4=2*(k/2)+4 by omega, rank_even, rank_even, hu]
    split_ifs <;> omega
  · rw [show k+6=2*(k/2+1)+1+4 by omega, show k+4=2*(k/2)+1+4 by omega, rank_odd, rank_odd, hv]
    split_ifs <;> omega

theorem int_stride (hs : hereStep) (hb : hereBase) (n : ℕ) (hn : 5 ≤ n) :
    (a (n+2) : ℤ) = 2*(a n : ℤ) + (if n%4 ≤ 1 then 2 else 1) := by
  have h := stride hs hb n hn
  split_ifs at * <;> exact_mod_cast h

theorem high_rec (hs : hereStep) (hb : hereBase) (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = a (n-1) + a (n-2) - a (n-3) + 2*a (n-4) - 2*a (n-5) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+10 := ⟨n-10,by omega⟩
  have ha := int_stride hs hb (k+5) (by omega)
  have h₂ := int_stride hs hb (k+6) (by omega)
  have h₃ := int_stride hs hb (k+7) (by omega)
  have h₄ := int_stride hs hb (k+8) (by omega)
  simp only [show k+10-1=k+9 by omega, show k+10-2=k+8 by omega,
    show k+10-3=k+7 by omega, show k+10-4=k+6 by omega, show k+10-5=k+5 by omega]
  have hd : ((if (k+8)%4 ≤ 1 then 2 else 1) : ℤ) - (if (k+7)%4 ≤ 1 then 2 else 1) +
      (if (k+6)%4 ≤ 1 then 2 else 1) - (if (k+5)%4 ≤ 1 then 2 else 1) = 0 := by
    split_ifs <;> omega
  linear_combination h₄ - h₃ + h₂ - ha + hd

set_option maxHeartbeats 800000 in
theorem from_ranks (hs : hereStep) (hb : hereBase) :
    (PowerSeries.mk fun n => if n=0 then (0:ℤ) else (a n:ℤ)) *
        ((1-X)*(1+X^2)*(1-2*X^2)) =
      X*(1+X+X^2+X^4-2*X^5+2*X^6-2*X^7+X^8) ∧
    ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = a (n-1) + a (n-2) - a (n-3) + 2*a (n-4) - 2*a (n-5) := by
  refine ⟨?_,high_rec hs hb⟩
  let S := PowerSeries.mk fun n => if n=0 then (0:ℤ) else (a n:ℤ)
  change S * _ = _
  have det : S * ((1-X)*(1+X^2)*(1-2*X^2)) =
      S-S*X^1-S*X^2+S*X^3-(S*X^4+S*X^4)+(S*X^5+S*X^5) := by ring
  have num : (X*(1+X+X^2+X^4-2*X^5+2*X^6-2*X^7+X^8) : PowerSeries ℤ) =
      X^1+X^2+X^3+X^5-(X^6+X^6)+(X^7+X^7)-(X^8+X^8)+X^9 := by ring
  rw [det,num]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,coeff_mul_X_pow',S,coeff_mk,coeff_X_pow]
  by_cases hn : 10 ≤ n
  · have hr := high_rec hs hb n hn
    simp (disch := omega) only [if_pos, if_neg]
    omega
  · obtain ⟨h₂,h₃⟩ := pair_init hb
    have h1 : a 1 = 1 := a_byRank hs hb 0
    have h2 : a 2 = 2 := a_byRank hs hb 1
    have h3 : a 3 = 4 := a_byRank hs hb 2
    have h4 : a 4 = 5 := a_byRank hs hb 3
    have h5 : a 5 = 10 := (a_byRank hs hb 4).trans h₂
    have h6 : a 6 = 11 := (a_byRank hs hb 5).trans h₃
    have h7 := stride hs hb 5 (by decide)
    have h8 := stride hs hb 6 (by decide)
    have h9 := stride hs hb 7 (by decide)
    norm_num [h5,h6] at h7 h8
    norm_num [h7] at h9
    interval_cases n <;> norm_num [h1,h2,h3,h4,h5,h6,h7,h8,h9]

end A299322

theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main := A299322.from_ranks @A299322.rankStep A299322.baseRanks
