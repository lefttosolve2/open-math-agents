import OMAStatements.S_mo_62145
import Mathlib

open OMA.S_mo_62145
namespace OddSequence

private noncomputable def f : Seq := fun i => Finsupp.single 0 (i.sign : ℂ)

private def parity (c : ℤ) : ℂ := if Even c then 1 else -1

private lemma parity_add (c d : ℤ) : parity (c+d) = parity c * parity d := by
  simp only [parity, Int.even_add]
  split_ifs <;> simp_all

private lemma parity_neg (c : ℤ) : parity (-c) = parity c := by simp [parity]

private def val (p : Op) := pair p (fun _ _ c => parity c)
private def slope (p : Op) := pair p (fun _ b c => (b : ℂ) * parity c)

private lemma pair_cons (m : Term) (p : Op) (v : ℤ → ℤ → ℤ → ℂ) :
    pair (m::p) v = m.coeff * v m.a m.b m.c + pair p v := by simp [pair]

private lemma pair_append (p q : Op) (v : ℤ → ℤ → ℤ → ℂ) :
    pair (p++q) v = pair p v + pair q v := by simp [pair]

private lemma pair_congr (p : Op) (v w : ℤ → ℤ → ℤ → ℂ)
    (h : ∀ m ∈ p, v m.a m.b m.c = w m.a m.b m.c) : pair p v = pair p w := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [pair_cons, pair_cons, h m (by simp), ih (fun t ht => h t (by simp [ht]))]

private lemma pair_sum {ι : Type} (s : Finset ι) (p : Op) (v : ι → ℤ → ℤ → ℤ → ℂ) :
    pair p (fun a b c => ∑ j ∈ s, v j a b c) = ∑ j ∈ s, pair p (v j) := by
  induction p with
  | nil => simp [pair]
  | cons m p ih =>
    simp only [pair_cons, ih, Finset.mul_sum, Finset.sum_add_distrib]

private lemma bounded (p : Op) : ∃ B : ℤ, 0 ≤ B ∧
    ∀ m ∈ p, -B ≤ m.a ∧ m.a ≤ B ∧ -B ≤ m.b := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons m p ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨max B (max (-m.a) (max m.a (-m.b))), by omega, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | ht
    · omega
    · specialize h n ht
      omega

private lemma ann_val (p : Op) (hp : annihilates p f) : val p = 0 := by
  classical
  obtain ⟨B,hB,h⟩ := bounded p
  let i := 2*B+1
  let S := (p.map fun m => m.a+i*m.c).toFinset
  let w (j : ℤ) := parity ((j+B)/i)
  have hterm (m : Term) (hm : m ∈ p) :
      parity m.c = ∑ j ∈ S, w j * f (i+m.b) (j-m.a-i*m.c) := by
    obtain ⟨ha,ha',hb⟩ := h m hm
    have hi : 0 < i := by dsimp [i]; omega
    have hb' : 0 < i+m.b := by dsimp [i]; omega
    have hs : m.a+i*m.c ∈ S := by simp [S]; exact ⟨m,hm,rfl⟩
    have hw : w (m.a+i*m.c) = parity m.c := by
      dsimp [w]
      rw [show m.a+i*m.c+B = (m.a+B)+m.c*i by ring,
        Int.add_mul_ediv_right _ _ hi.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by dsimp [i]; omega), zero_add]
    rw [Finset.sum_eq_single (m.a+i*m.c)]
    · simpa [f, Int.sign_eq_one_of_pos hb', show m.a+i*m.c-m.a-i*m.c = 0 by ring] using hw.symm
    · intro j _ hj
      have hz : j-m.a-i*m.c ≠ 0 := by omega
      simp [f,hz]
    · simp [hs]
  unfold val
  rw [pair_congr p _ (fun a b c => ∑ j ∈ S, w j * f (i+b) (j-a-i*c)) hterm,
    pair_sum S p (fun j a b c => w j * f (i+b) (j-a-i*c))]
  apply Finset.sum_eq_zero
  intro j _
  have distrib (q : Op) :
      pair q (fun a b c => w j * f (i+b) (j-a-i*c)) =
      w j * pair q (fun a b c => f (i+b) (j-a-i*c)) := by
    induction q with
    | nil => simp [pair]
    | cons m q ih => rw [pair_cons, pair_cons, ih]; ring
  rw [distrib, hp, mul_zero]

private lemma sym_slope (q : Op) (hq : symmetric q) : slope q = 0 := by
  have hx (p : Op) : pair p (fun _ (b c : ℤ) => ((-b : ℤ) : ℂ) * parity (-c)) = -slope p := by
    induction p with
    | nil => simp [pair,slope]
    | cons m p ih =>
      simp only [slope, pair_cons] at ih ⊢
      rw [ih, parity_neg, Int.cast_neg]; ring
  have := hq (fun _ b c => (b : ℂ) * parity c)
  change slope q = _ at this
  rw [hx] at this
  linear_combination this / 2

private lemma slope_row (m : Term) (q : Op) :
    slope (q.map (prodTerm m)) =
      m.coeff * parity m.c * ((m.b : ℂ) * val q + slope q) := by
  induction q with
  | nil => simp [slope,val,pair]
  | cons n q ih =>
    simp only [List.map_cons, slope, val, pair_cons] at ih ⊢
    rw [ih]
    simp only [prodTerm, parity_add, Int.cast_add]
    ring

private lemma left_slope (p q : Op) (hv : val q = 0) (hd : slope q = 0) :
    slope (prod p q) = 0 := by
  induction p with
  | nil => simp [prod,slope,pair]
  | cons m p ih =>
    change pair ((q.map (prodTerm m)) ++ prod p q) _ = 0
    rw [pair_append]
    change slope (q.map (prodTerm m)) + slope (prod p q) = 0
    simp [slope_row,hv,hd,ih]

private def witness : Op :=
  [⟨0,1,2,1⟩,⟨0,0,2,-1⟩,⟨0,1,1,-1⟩,⟨0,0,1,1⟩,
   ⟨-1,1,1,-1⟩,⟨-1,0,1,1⟩,⟨-1,1,0,1⟩,⟨-1,0,0,-1⟩]

private lemma witness_ann : annihilates witness f := by
  intro i j
  by_cases h : i = 0
  · subst i; simp [witness,pair,f]
  by_cases h' : i = -1
  · subst i; norm_num [witness,pair,f] <;> ring
  have hs : (i+1).sign = i.sign := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg h]
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos h]
  simp [witness,pair,f,hs]

theorem disproof : ¬ (type_of% @OMA.S_mo_62145.main) := by
  intro H
  have odd : ∀ i, f (-i) = -f i := by
    intro i
    simp [f,Int.sign_neg,Finsupp.single_neg]
  obtain ⟨terms,ht,eqv⟩ := H f odd witness witness_ann
  have hzero : slope (terms.flatMap fun z => prod z.1 z.2) = 0 := by
    clear eqv
    induction terms with
    | nil => simp [slope,pair]
    | cons z t ih =>
      have hz := ht z (by simp)
      have htail := ih (fun z hz => ht z (by simp [hz]))
      simp only [List.flatMap_cons,slope,pair_append] at htail ⊢
      change slope (prod z.1 z.2) + _ = 0
      rw [left_slope _ _ (ann_val _ hz.2) (sym_slope _ hz.1),zero_add,htail]
  have he : slope witness = slope (terms.flatMap fun z => prod z.1 z.2) := eqv _
  rw [hzero] at he
  norm_num [slope,witness,pair,parity] at he

end OddSequence

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62145.main) := OddSequence.disproof
