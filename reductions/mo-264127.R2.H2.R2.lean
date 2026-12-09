import OMAReductions.R_mo_264127_R2

/-!
Remove the common clock for the direct oriented contact. Once that clock has been
deleted, exactly two successful marks must pass through a common neighbor. The
deficit in common neighbors is therefore a quadratic budget for all longer detours.
The induced-sample degree and clique transfer follows reduction mo-264127.R2.H2.R1.
-/
namespace OMA.R_mo_264127_R2_H2_R2
open OMA.S_mo_264127
open scoped BigOperators

private theorem countsTwo {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    [DecidableRel R] {i j : V} (hij : i ≠ j) (n : ¬ R i j) :
    successes R i j 2 = (Finset.univ.filter fun a => R i a ∧ R a j).card := by
  classical
  let f (w : Fin 2 → V × V) := (w 0).2
  have chars (w : Fin 2 → V × V) : hit R i j 2 w ↔
      i = (w 0).1 ∧ R i (f w) ∧ (f w, j) = w 1 ∧ R (f w) j := by
    simp only [hit, Fin.tail, Fin.succ_zero_eq_one, f]
    constructor
    · rintro ((eq | ⟨ha,hr,hb⟩) | ⟨ha,hr,hb | ⟨hc,hs,hd⟩⟩)
      · exact (hij eq).elim
      · exact (n (ha.symm ▸ hb ▸ hr)).elim
      · exact (n (ha.symm ▸ hb ▸ hr)).elim
      · exact ⟨ha, ha ▸ hr, Prod.ext hc hd.symm, hc ▸ hd ▸ hs⟩
    · rintro ⟨ha,hr,hp,hs⟩
      have hc := congrArg Prod.fst hp
      have hd := congrArg Prod.snd hp
      exact Or.inr ⟨ha, ha ▸ hr, Or.inr ⟨hc, hc ▸ hd ▸ hs, hd.symm⟩⟩
  unfold successes
  apply Finset.card_bij (fun w _ => f w)
  · intro w hw
    obtain ⟨_,h,_,h'⟩ := (chars w).mp (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,h'⟩
  · intro a ha b hb he
    obtain ⟨ai,_,aj,_⟩ := (chars a).mp (Finset.mem_filter.mp ha).2
    obtain ⟨bi,_,bj,_⟩ := (chars b).mp (Finset.mem_filter.mp hb).2
    funext k
    fin_cases k
    · exact Prod.ext (ai.symm.trans bi) he
    · exact aj.symm.trans ((congrArg (fun v => (v,j)) he).trans bj)
  · intro a ha
    obtain ⟨_,hra,har⟩ := Finset.mem_filter.mp ha
    refine ⟨![(i,a), (a,j)], Finset.mem_filter.mpr ⟨Finset.mem_univ _, (chars _).mpr ?_⟩, rfl⟩
    exact ⟨rfl,hra,rfl,har⟩

private theorem expansion {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    [DecidableRel R] {i j : V} (ne : i ≠ j) (n : ¬ R i j) {t : ℝ} (ht : 0 ≤ t) :
    (∑' k : ℕ, (successes R i j k : ℝ) * t^k / k.factorial) =
    (∑' k : ℕ, (successes R i j (k+3) : ℝ) * t^(k+3) / (k+3).factorial) +
    ((Finset.univ.filter fun a => R i a ∧ R a j).card : ℝ) * t^2/2 := by
  classical
  have zero : successes R i j 0 = 0 := by simp [successes,hit,ne]
  have one : successes R i j 1 = 0 := by
    unfold successes
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro w _
    rintro (eq | ⟨ha,hr,hb⟩)
    · exact ne eq
    · exact n (ha.symm ▸ hb ▸ hr)
  have summable : Summable (fun k : ℕ => (successes R i j k : ℝ) * t^k / k.factorial) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial ((Fintype.card V : ℝ)^2 * t))
    rw [mul_pow]
    gcongr
    norm_cast
    simpa [successes, Fintype.card_fun, Fintype.card_prod, sq] using
      Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R i j k w)
  rw [← summable.sum_add_tsum_nat_add 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero, one, Nat.cast_zero,
    zero_mul, zero_div, zero_add, countsTwo R ne n]
  norm_num [Nat.factorial]
  ring

/-- Adding the direct rate-one clock multiplies the failure probability by exp(-t). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop) (i j : V), i ≠ j → R i j →
    ∀ t : ℝ, 0 ≤ t →
    1 - prob R i j t = Real.exp (-t) *
      (1 - prob (fun x y => R x y ∧ (x,y) ≠ (i,j)) i j t)

/-- Without the direct clock, the terms from three contacts onward may consume at
most the clique's surplus of two-contact paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V), G.Adj i j → (∀ v, G.degree v ≤ G.degree i) →
    (¬ ∃ C : Finset V, C.card = G.degree i ∧ i ∈ C ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) →
    (∃ p : G.Walk i j, p.IsPath ∧ ∃ z ∈ p.support, z ≠ i ∧ ¬ G.Adj i z) →
    ∀ t : ℝ, 0 < t →
    let R := fun x y => G.Adj x y ∧ (x,y) ≠ (i,j)
    let T := fun x y => clique G.Adj i x y ∧ (x,y) ≠ (i,j)
    let tail (P : V → V → Prop) :=
      ∑' k : ℕ, (successes P i j (k+3) : ℝ) * t^(k+3) / (k+3).factorial
    let common := (G.neighborFinset i ∩ G.neighborFinset j).card
    tail R ≤ tail T + ((G.degree i - 1 : ℕ) - (common : ℝ)) * t^2/2

theorem main : H1 → H2 → OMA.R_mo_264127_R2.H2 := by
  intro clock tail V G _ d hd S i j hij hs hn hp t ht
  classical
  let J := G.induce (↑S : Set V)
  let R := J.Adj
  let Q := clique R i
  let A : S → S → Prop := fun x y => R x y ∧ (x,y) ≠ (i,j)
  let B : S → S → Prop := fun x y => Q x y ∧ (x,y) ≠ (i,j)
  have hR : R i j := hij
  have ne : i ≠ j := J.ne_of_adj hR
  have hQ : Q i j := ⟨ne, Or.inl rfl, Or.inr hR⟩
  have nA : ¬ A i j := fun h => h.2 rfl
  have nB : ¬ B i j := fun h => h.2 rfl
  let emb : S ↪ V := Function.Embedding.subtype _
  have inc (v : S) : (J.neighborFinset v).map emb ⊆ G.neighborFinset v.val := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp hy)
  have src : J.degree i = d := by
    have eq : (J.neighborFinset i).map emb = G.neighborFinset i.val := by
      apply Finset.Subset.antisymm (inc i)
      intro y hy
      have hyi := (G.mem_neighborFinset _ _).mp hy
      exact Finset.mem_map.mpr ⟨⟨y,hs y hyi⟩,(J.mem_neighborFinset _ _).mpr hyi,rfl⟩
    simpa [SimpleGraph.card_neighborFinset_eq_degree,hd.degree_eq] using congrArg Finset.card eq
  have maxDeg (v : S) : J.degree v ≤ J.degree i := by
    simpa [src,SimpleGraph.card_neighborFinset_eq_degree,hd.degree_eq] using Finset.card_le_card (inc v)
  have noc : ¬∃ C : Finset S, C.card = J.degree i ∧ i ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → J.Adj x y := by
    rintro ⟨C,hcard,hi,adj⟩
    refine hn ⟨C.map emb,by simpa [src] using hcard,Finset.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    intro x hx y hy ne
    obtain ⟨x,hxC,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hyC,rfl⟩ := Finset.mem_map.mp hy
    exact adj x hxC y hyC (fun eq => ne (congrArg Subtype.val eq))
  change prob R i j t ≤ prob Q i j t
  suffices h : prob A i j t ≤ prob B i j t by
    have hr := clock S R i j ne hR t ht
    have hq := clock S Q i j ne hQ t ht
    change 1 - prob R i j t = _ * (1 - prob A i j t) at hr
    change 1 - prob Q i j t = _ * (1 - prob B i j t) at hq
    nlinarith [mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr h)]
  rcases eq_or_lt_of_le ht with e | pos
  · subst t
    have z (P : S → S → Prop) : prob P i j 0 = successes P i j 0 := by
      unfold prob
      rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
      simp
    rw [z,z]; rfl
  have cA : (Finset.univ.filter fun a => A i a ∧ A a j) =
      J.neighborFinset i ∩ J.neighborFinset j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, A, R]
    constructor
    · rintro ⟨⟨h,_⟩,h',_⟩; exact ⟨h,h'.symm⟩
    · rintro ⟨h,h'⟩
      exact ⟨⟨h,fun eq => h'.ne (congrArg Prod.snd eq).symm⟩,h'.symm,fun eq => h.ne (congrArg Prod.fst eq).symm⟩
  have cB : (Finset.univ.filter fun a => B i a ∧ B a j) = (J.neighborFinset i).erase j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset, B, Q, clique, R]
    constructor
    · rintro ⟨⟨⟨_,_,ha | ha⟩,_⟩,⟨h,_,_⟩,_⟩
      · subst a; tauto
      · exact ⟨h,ha⟩
    · rintro ⟨ha,hadj⟩
      exact ⟨⟨⟨hadj.ne,Or.inl trivial,Or.inr hadj⟩,fun eq => ha (congrArg Prod.snd eq)⟩,
        ⟨ha,Or.inr hadj,Or.inr hR⟩,fun eq => hadj.ne (congrArg Prod.fst eq).symm⟩
  have hmem : j ∈ J.neighborFinset i := (J.mem_neighborFinset _ _).mpr hR
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [expansion A ne nA ht, expansion B ne nB ht, cA, cB, Finset.card_erase_of_mem hmem,
    SimpleGraph.card_neighborFinset_eq_degree]
  have h := tail S J i j hij maxDeg noc hp t pos
  dsimp only at h
  change (∑' k : ℕ, (successes A i j (k+3) : ℝ) * t^(k+3) / (k+3).factorial) ≤
    (∑' k : ℕ, (successes B i j (k+3) : ℝ) * t^(k+3) / (k+3).factorial) +
    _ at h
  linarith

end OMA.R_mo_264127_R2_H2_R2
