import OMAStatements.S_arxiv_2609_09972
import Mathlib

/-!
# A joint-survival criterion for strict separation on the integer lattice

Write θ(r) for the probability that the origin survives. The first hypothesis
asks for rates above the survival threshold with arbitrarily small θ. In the
usual contact process this follows from finiteness of the critical rate,
critical extinction and upper semicontinuity of survival. The second
hypothesis asks for an exponential joint-survival estimate on self-avoiding
spatial paths whenever θ is small.

The proof enumerates finite path histories as a pair consisting of the
current site and the set of already visited sites. There are at most 2d
possible initial steps. Every later step rules out at least the predecessor,
leaving at most 2d-1 choices. A finite union bound then shows that path
probabilities decaying faster than (2d-1)^(-n) preclude percolation.

Source: J. Fernley and E. Jacob, arXiv:2609.09972, Section 1.
The planar and higher-dimensional lattice estimate H2 remains open.
-/

namespace OMA.R_arxiv_2609_09972_R1

open OMA.S_arxiv_2609_09972 MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

set_option maxHeartbeats 4000000 in
private theorem finite_path_criterion (d₀ : ℕ) (r₀ : ℝ≥0) (C₀ q₀ : ℝ)
    (hC₀ : 0≤C₀) (hq₀ : 0≤q₀) (hslow₀ : (2*d₀-1:ℕ)*q₀<1)
    (hb₀ : ∀ (n : ℕ) (p : Fin (n+2) → Site d₀), p 0=0 → Function.Injective p →
      (∀ i j, i.val+1=j.val → Nearest (p i) (p j)) →
      clockLaw d₀ {w | ∀ i, Survives w r₀ (p i)} ≤ ENNReal.ofReal (C₀*q₀^n)) :
    clockLaw d₀ {w | OriginPercolates w r₀} = 0 := by
  classical

  let shift {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
    Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

  let adj {d : ℕ} (x : Site d) : Finset (Site d) := Finset.univ.image (shift x)

  have adj_card {d : ℕ} (x : Site d) : (adj x).card ≤ 2*d := by
    simpa [adj,Nat.mul_comm] using (card_image_le (s:=Finset.univ) (f:=shift x))

  have adj_symm {d : ℕ} {x y : Site d} (h : y∈adj x) : x∈adj y := by
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(i,!b),mem_univ _,?_⟩
    ext j
    by_cases e : j=i
    · subst j; cases b <;> simp [shift]
    · simp [shift,Function.update_of_ne e]

  have adj_of_nearest {d : ℕ} {x y : Site d} (h : Nearest x y) : y∈adj x := by
    classical
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hh
      simp [Nearest,hh] at h
    let a (j : Fin d) := (x j-y j).natAbs
    change ∑ j, a j=1 at h
    have hpart := sum_erase_add (s:=Finset.univ) a (mem_univ i)
    have hpos : 0<a i := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)
    have hai : a i=1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, a j=0 := by omega
    have other (j : Fin d) (hj : j≠i) : x j=y j := by
      have v := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest j (by simp [hj])
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp v)
    rcases Int.natAbs_eq_iff.mp hai with h1|h1
    · refine mem_image.mpr ⟨(i,false),mem_univ _,?_⟩
      ext j; by_cases hj : j=i
      · subst j; simp [shift]; omega
      · simpa [shift,Function.update_of_ne hj] using other j hj
    · refine mem_image.mpr ⟨(i,true),mem_univ _,?_⟩
      ext j; by_cases hj : j=i
      · subst j; simp [shift]; omega
      · simpa [shift,Function.update_of_ne hj] using other j hj

  let State (d : ℕ) := Site d × Finset (Site d)

  let next {d : ℕ} (s : State d) : Finset (State d) :=
    ((adj s.1) \ s.2).image fun y => (y,insert y s.2)

  let states (d n : ℕ) : Finset (State d) :=
    Nat.rec {(0,{0})} (fun _ prior => prior.biUnion next) n
  have st0 (d : ℕ) : states d 0 = {(0,{0})} := rfl
  have stN (d n : ℕ) : states d (n+1) = (states d n).biUnion next := rfl

  have current_mem {d n : ℕ} {s : State d} (hs : s∈states d n) : s.1∈s.2 := by
    cases n with
    | zero => simp [st0,stN] at hs; subst s; simp
    | succ n =>
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hs
      obtain ⟨y,_,rfl⟩ := mem_image.mp ht
      simp

  have predecessor {d n : ℕ} {s : State d} (hs : s∈states d (n+1)) :
      ∃ y, y∈adj s.1 ∧ y∈s.2 := by
    obtain ⟨t,ht,hn⟩ := mem_biUnion.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact ⟨t.1,adj_symm (mem_sdiff.mp hy).1,mem_insert_of_mem (current_mem ht)⟩

  have count_positive (d n : ℕ) : (states d (n+1)).card ≤ 2*d*(2*d-1)^n := by
    have next_card (s : State d) : (next s).card ≤ (adj s.1 \ s.2).card :=
      card_image_le
    induction n with
    | zero =>
      simp only [st0,stN,singleton_biUnion,pow_zero,mul_one]
      exact ((next_card (0,{0})).trans (card_le_card sdiff_subset)).trans (adj_card _)
    | succ n ih =>
      have bound (s : State d) (hs : s∈states d (n+1)) : (next s).card ≤ 2*d-1 := by
        obtain ⟨y,hy,hv⟩ := predecessor hs
        have sub : adj s.1 \ s.2 ⊆ (adj s.1).erase y := by
          intro z hz
          exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ hv),(mem_sdiff.mp hz).1⟩
        have he := card_erase_of_mem hy
        have ha := adj_card s.1
        exact (next_card s).trans ((card_le_card sub).trans (by omega))
      calc (states d (n+1+1)).card ≤ ∑ t ∈ states d (n+1), (next t).card := card_biUnion_le
        _ ≤ ∑ _ ∈ states d (n+1), (2*d-1) := sum_le_sum bound
        _ = (states d (n+1)).card*(2*d-1) := by simp
        _ ≤ _ := by rw [pow_succ,← mul_assoc]; gcongr

  have encode {d n : ℕ} (p : Fin (n+1) → Site d) (h0 : p 0 = 0)
      (hi : Function.Injective p) (ha : ∀ i j, i.val+1=j.val → Nearest (p i) (p j)) :
      (p (Fin.last n),Finset.univ.image p) ∈ states d n := by
    induction n with
    | zero =>
      simpa [st0,stN,Fin.univ_succ, h0]
    | succ n ih =>
      let q (i : Fin (n+1)) := p i.castSucc
      have hprev : (q (Fin.last n),Finset.univ.image q) ∈ states d n :=
        ih q h0 (hi.comp (Fin.castSucc_injective _)) (fun i j hij => ha i.castSucc j.castSucc hij)
      have he : Finset.univ.image p = insert (p (Fin.last (n+1))) (Finset.univ.image q) := by
        ext z
        simp only [mem_image,mem_univ,true_and,mem_insert]
        constructor
        · rintro ⟨i,rfl⟩
          induction i using Fin.lastCases with
          | last => exact Or.inl rfl
          | cast i => exact Or.inr ⟨i,rfl⟩
        · rintro (rfl|⟨i,rfl⟩)
          · exact ⟨_,rfl⟩
          · exact ⟨i.castSucc,rfl⟩
      rw [he]
      apply mem_biUnion.mpr
      refine ⟨_,hprev,mem_image.mpr ⟨_,mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩⟩
      · exact adj_of_nearest (ha (Fin.last n).castSucc (Fin.last (n+1)) rfl)
      · rintro hz
        obtain ⟨i,_,eq⟩ := mem_image.mp hz
        exact Fin.castSucc_ne_last _ (hi eq)

  have nearest_of_adj {d : ℕ} {x y : Site d} (hy : y∈adj x) : Nearest x y := by
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hy
    unfold Nearest
    rw [Finset.sum_eq_single i]
    · cases b <;> simp [shift]
    · intro j _ hj
      simp [shift,Function.update_of_ne hj]
    · simp

  have decode {d n : ℕ} {s : State d} (hs : s∈states d n) :
      ∃ p : Fin (n+1) → Site d, p 0=0 ∧ p (Fin.last n)=s.1 ∧
        Function.Injective p ∧ (∀ i j, i.val+1=j.val → Nearest (p i) (p j)) ∧ Finset.univ.image p=s.2 := by
    induction n generalizing s with
    | zero =>
      simp only [st0,stN,mem_singleton] at hs
      subst s
      refine ⟨fun _ => 0,rfl,rfl,fun i j _ => Fin.ext (by omega),?_,by simp⟩
      intro i j h; omega
    | succ n ih =>
      obtain ⟨t,ht,hn⟩ := mem_biUnion.mp hs
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      obtain ⟨p,h0,hl,hin,ha,he⟩ := ih ht
      have ne (i : Fin (n+1)) : p i ≠ y := by
        rintro rfl
        apply (mem_sdiff.mp hy).2
        rw [← he]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      let q : Fin (n+1+1) → Site d := Fin.snoc p y
      have qc (i : Fin (n+1)) : q i.castSucc=p i := Fin.snoc_castSucc _ _ _
      have ql : q (Fin.last (n+1))=y := Fin.snoc_last _ _
      refine ⟨q,(qc 0).trans h0,ql,?_,?_,?_⟩
      · intro i j h
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        case last.last => rfl
        case last.cast j => exact False.elim (ne j (by simpa only [ql,qc] using h.symm))
        case cast.last i => exact False.elim (ne i (by simpa only [ql,qc] using h))
        case cast.cast i j => exact congrArg Fin.castSucc (hin (by simpa only [qc] using h))
      · intro i j hh
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        case last.last => omega
        case last.cast j => simp only [Fin.val_last,Fin.val_castSucc] at hh; omega
        case cast.last i =>
          have ei : i=Fin.last n := by apply Fin.ext; simp only [Fin.val_last,Fin.val_castSucc] at hh ⊢; omega
          rw [ei,qc,ql,hl]
          exact nearest_of_adj (mem_sdiff.mp hy).1
        case cast.cast i j => simpa only [qc] using! ha i j hh
      · rw [← he]
        ext v
        simp only [mem_image,mem_univ,true_and,mem_insert]
        constructor
        · rintro ⟨i,rfl⟩
          induction i using Fin.lastCases with
          | last => exact Or.inl ql
          | cast i => exact Or.inr ⟨i,(qc i).symm⟩
        · rintro (rfl|⟨i,rfl⟩)
          · exact ⟨_,ql⟩
          · exact ⟨i.castSucc,qc i⟩

  have percolation_sum (d n : ℕ) (r : ℝ≥0) :
      clockLaw d {w | OriginPercolates w r} ≤
        ∑ s ∈ states d n, clockLaw d {w | ∀ v ∈ s.2, Survives w r v} := by
    let E (s : State d) := {w : Clocks d | ∀ v ∈ s.2, Survives w r v}
    have sub : {w : Clocks d | OriginPercolates w r} ⊆ ⋃ s ∈ states d n, E s := by
      intro w hw
      obtain ⟨p,h0,hi,hs,ha⟩ := hw n
      apply Set.mem_iUnion.mpr
      refine ⟨_,Set.mem_iUnion.mpr ⟨encode p h0 hi ha,?_⟩⟩
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact hs j
    exact (measure_mono sub).trans (measure_biUnion_finset_le _ _)

  have zero_of_tree_bound (d : ℕ) (r : ℝ≥0) (C q : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
      (hslow : (2*d-1:ℕ)*q < 1)
      (path_bound : ∀ (n : ℕ) (p : Fin (n+2) → Site d), p 0=0 → Function.Injective p →
        (∀ i j, i.val+1=j.val → Nearest (p i) (p j)) →
        clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C*q^n)) :
      clockLaw d {w | OriginPercolates w r} = 0 := by
    let μ := clockLaw d
    let S := {w : Clocks d | OriginPercolates w r}
    have bound (n : ℕ) : μ S ≤ ENNReal.ofReal (((2*d:ℕ):ℝ)*C*(((2*d-1:ℕ):ℝ)*q)^n) := by
      calc _ ≤ ∑ s ∈ states d (n+1), μ {w | ∀ v ∈ s.2, Survives w r v} := percolation_sum d (n+1) r
        _ ≤ ∑ _s ∈ states d (n+1), ENNReal.ofReal (C*q^n) := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨p,h0,_,hi,ha,he⟩ := decode (d:=d) (n:=n+1) (s:=s) hs
          have ee : {w : Clocks d | ∀ v ∈ s.2, Survives w r v} = {w | ∀ i, Survives w r (p i)} := by
            rw [← he]
            ext w
            simp
          rw [ee]
          exact path_bound n p h0 hi ha
        _ = (states d (n+1)).card * ENNReal.ofReal (C*q^n) := by simp [nsmul_eq_mul]
        _ ≤ ((2*d*(2*d-1)^n:ℕ):ℝ≥0∞) * ENNReal.ofReal (C*q^n) := by
          gcongr
          exact_mod_cast count_positive d n
        _ = _ := by
          rw [show ((2*d:ℕ):ℝ)*C*(((2*d-1:ℕ):ℝ)*q)^n =
            ((2*d*(2*d-1)^n:ℕ):ℝ)*(C*q^n) by push_cast; ring,
            ENNReal.ofReal_mul (show 0 ≤ ((2*d*(2*d-1)^n:ℕ):ℝ) by positivity)]
          rw [ENNReal.ofReal_natCast]
    have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0≤((2*d-1:ℕ):ℝ)*q by positivity) hslow).const_mul (((2*d:ℕ):ℝ)*C)
    rw [mul_zero] at decay
    have last := (ENNReal.continuous_ofReal.tendsto 0).comp decay
    apply bot_unique
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using! last) bound

  exact zero_of_tree_bound d₀ r₀ C₀ q₀ hC₀ hq₀ hslow₀ hb₀

/-- Arbitrarily low one-site survival density at some genuinely supercritical rates. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
  ∃ r : ℝ≥0, survivalThreshold d < (r:ℝ≥0∞) ∧
    clockLaw d {w | Survives w r (0 : Site d)} ≤ ENNReal.ofReal ε

/-- At each dimension, sufficiently low one-site density implies geometric
decay of joint survival along every rooted self-avoiding spatial path. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ≥0,
  clockLaw d {w | Survives w r (0 : Site d)} ≤ ENNReal.ofReal ε →
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ (2*d-1:ℕ)*q < 1 ∧
    ∀ (n : ℕ) (p : Fin (n+2) → Site d), p 0=0 → Function.Injective p →
      (∀ i j, i.val+1=j.val → Nearest (p i) (p j)) →
      clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C*q^n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_09972.main := by
  intro small paths d hd
  obtain ⟨ε,hε,hb⟩ := paths d hd
  obtain ⟨r,hr,hs⟩ := small d hd ε hε
  obtain ⟨C,q,hC,hq,hslow,hh⟩ := hb r hs
  apply hr.trans_le
  exact le_sSup ⟨r,rfl,finite_path_criterion d r C q hC hq hslow hh⟩

end OMA.R_arxiv_2609_09972_R1
