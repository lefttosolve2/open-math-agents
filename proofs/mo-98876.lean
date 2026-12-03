import OMAStatements.S_mo_98876

namespace D8Piles
open OMA.S_mo_98876

def hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ := ∑ i : Fin t,if x i=r then 1 else 0

lemma hist_card {t : ℕ} (x : Fin t → ℕ) (r : ℕ) :
    hist x r=((Finset.univ.filter (fun i : Fin t => x i=r)).card : ℚ) := by
  rw [Finset.card_filter]
  simp only [hist,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

lemma active_card {t : ℕ} (x : Fin t → ℕ) : ((active x).card : ℚ)=(t : ℚ)-hist x 0 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => 0<x i)
  have he : (Finset.univ.filter (fun i : Fin t => ¬ 0<x i))=
      Finset.univ.filter (fun i : Fin t => x i=0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [he] at h
  have hc : ((active x).card : ℚ)+((Finset.univ.filter (fun i : Fin t => x i=0)).card : ℚ)=t := by
    have hn : (active x).card+(Finset.univ.filter (fun i : Fin t => x i=0)).card=t := by
      simpa only [active,Finset.card_univ,Fintype.card_fin] using h
    exact_mod_cast hn
  rw [hist_card]
  linarith

lemma hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (a r : ℕ) :
    hist (Function.update x i a) r=hist x r+(if a=r then 1 else 0)-(if x i=r then 1 else 0) := by
  let g : Fin t → ℚ := fun j => if x j=r then 1 else 0
  have he : (fun j : Fin t => (if Function.update x i a j=r then 1 else 0 : ℚ))=
      Function.update g i (if a=r then 1 else 0) := by
    funext j
    by_cases hj : j=i
    · subst j;simp [g]
    · simp [hj,g]
  have hsum := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) g
  have hnew := Finset.sum_update_of_mem (Finset.mem_univ i) g (if a=r then 1 else 0)
  change (∑ j : Fin t,if Function.update x i a j=r then (1:ℚ) else 0)=_
  rw [he,hnew]
  change _=(∑ j : Fin t,g j)+(if a=r then 1 else 0)-g i
  rw [hsum]
  ring

lemma hist_move {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    hist (Function.update x i (x i-1))=move (hist x) (x i) := by
  funext r
  exact hist_update x i (x i-1) r

lemma hist_const (t s r : ℕ) : hist (fun _ : Fin t => s) r=
    if s=r then (t : ℚ) else 0 := by
  by_cases h : s=r <;> simp [hist,h]
end D8Piles
namespace D8Piles
open OMA.S_mo_98876

lemma recurrence (t s k : ℕ) (payoff : ℚ → ℚ) (x : Fin t → ℕ)
    (hb : ∀ i,x i ≤ s) : labeled payoff k x=bySize t s payoff k (hist x) := by
  induction k generalizing x with
  | zero => simp only [labeled,bySize,active_card]
  | succ k ih =>
    let F : ℕ → ℚ := fun r => bySize t s payoff k (move (hist x) r)
    have hmaps : ∀ i ∈ active x,x i ∈ Finset.Icc 1 s := by
      intro i hi
      have hp := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨by omega,hb i⟩
    have hterms (i : Fin t) : labeled payoff k (Function.update x i (x i-1))=F (x i) := by
      have hn : ∀ j,Function.update x i (x i-1) j ≤ s := by
        intro j
        by_cases hj : j=i
        · subst j
          simpa only [Function.update_self] using (Nat.sub_le (x i) 1).trans (hb i)
        · simpa only [Function.update_of_ne hj] using hb j
      rw [ih _ hn,hist_move]
    have hnum : (∑ i ∈ active x,labeled payoff k (Function.update x i (x i-1)))=
        ∑ r ∈ Finset.Icc 1 s,hist x r*bySize t s payoff k (move (hist x) r) := by
      calc
        _ = ∑ i ∈ active x,F (x i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterms i
        _ = ∑ r ∈ Finset.Icc 1 s,∑ i ∈ (active x).filter (fun i => x i=r),F r :=
          (Finset.sum_fiberwise_of_maps_to' hmaps F).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrp : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have he : (active x).filter (fun i => x i=r)=
              Finset.univ.filter (fun i : Fin t => x i=r) := by
            ext i
            simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
            constructor
            · exact And.right
            · intro hi
              exact ⟨by omega,hi⟩
          rw [he,Finset.sum_const]
          simp only [nsmul_eq_mul]
          rw [← hist_card]
    change (∑ i ∈ active x,labeled payoff k (Function.update x i (x i-1)))/((active x).card : ℚ)=_
    rw [hnum,active_card]
    rfl

lemma whole : ∀ t s k : ℕ,k < s*t → ∀ payoff : ℚ → ℚ,
    labeled payoff k (fun _ : Fin t => s)=
      bySize t s payoff k (fun r => if s=r then (t : ℚ) else 0) := by
  intro t s k _ payoff
  have hh := recurrence t s k payoff (fun _ => s) (by intro i;exact le_rfl)
  have he : hist (fun _ : Fin t => s)=(fun r => if s=r then (t : ℚ) else 0) :=
    funext (hist_const t s)
  simpa only [he] using hh
end D8Piles
theorem OMA.solution : type_of% @OMA.S_mo_98876.main := D8Piles.whole
