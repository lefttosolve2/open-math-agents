/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Tister (upstream commit 92660448b563690b66ed2dc9987699be4dfbb352).
Proof from @bufoproover (PR #187814, commit 3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf).
Earlier formalization by @dotneet (upstream commit 3af628d94453ec88851db8822d16b950322e12e1).
Source: https://github.com/bufoproover/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/oeis-a359008.lean
Changes: proved the optional walk agrees with the upstream greedy iteration and never blocks.
-/

import OMAStatements.S_oeis_a359008

open Set Filter Topology

namespace Sidewalk359008

private def walk : ℕ → Option (ℕ × Finset ℕ)
  | 0 => some (0, {0})
  | t + 1 =>
    match walk t with
    | none => none
    | some (s, visited) =>
      let k := Nat.div s 2 + 1
      if k ≤ s ∧ s - k ∉ visited then
        some (s - k, insert (s - k) visited)
      else if s + k ∉ visited then
        some (s + k, insert (s + k) visited)
      else
        none

def up (s : ℕ) : ℕ := (3 * s + 1) / 2

def dest (s : ℕ) (V : Finset ℕ) : ℕ := if s / 2 ∈ V then up s else s / 2

def state : ℕ → ℕ × Finset ℕ
  | 0 => (1, {0, 1})
  | t + 1 => let (s, V) := state t; let x := dest s V; (x, insert x V)

structure Good (s : ℕ) (V : Finset ℕ) : Prop where
  zero_mem : 0 ∈ V
  cur_mem : s ∈ V
  pos : 0 < s
  past_down : ∀ z ∈ V, z ≠ s → z / 2 ∈ V
  past_up : ∀ z, 0 < z → up z ∈ V → z ∈ V ∧ z ≠ s
  anchor : ∃ a ∈ V, a < s ∧ 3 * a ≤ 2 * s + 1 ∧ 2 * s ≤ 3 * a + 2

lemma good_initial : Good 1 {0, 1} := by
  refine ⟨by simp, by simp, by decide, ?_, ?_, ⟨0, by simp, by decide, by decide, by decide⟩⟩
  · intro z hz hn
    simp at hz
    rcases hz with rfl | rfl <;> simp_all
  · intro z hz hu
    simp at hu
    unfold up at hu
    omega

lemma next_new {s V} (g : Good s V) : dest s V ∉ V := by
  unfold dest
  split
  · exact fun h => (g.past_up s g.pos h).2 rfl
  · assumption

lemma good_next {s V} (g : Good s V) : Good (dest s V) (insert (dest s V) V) := by
  let x := dest s V
  change Good x (insert x V)
  have hn : x ∉ V := next_new g
  have hx : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    exact hn (this ▸ g.zero_mem)
  have hs : s < up s := by unfold up; have := g.pos; omega
  refine ⟨Finset.mem_insert_of_mem g.zero_mem, Finset.mem_insert_self .., hx, ?_, ?_, ?_⟩
  · intro z hz hne
    have hz' : z ∈ V := (Finset.mem_insert.mp hz).resolve_left hne
    by_cases hzs : z = s
    · subst z
      by_cases hb : s / 2 ∈ V
      · exact Finset.mem_insert_of_mem hb
      · exact Finset.mem_insert.mpr (Or.inl (by simp [x, dest, hb]))
    · exact Finset.mem_insert_of_mem (g.past_down z hz' hzs)
  · intro z hz huz
    have finish (h : z ∈ V) : z ∈ insert x V ∧ z ≠ x :=
      ⟨Finset.mem_insert_of_mem h, fun e => hn (e ▸ h)⟩
    rcases Finset.mem_insert.mp huz with he | hv
    · apply finish
      by_cases hb : s / 2 ∈ V
      · have hh : up z = up s := by simpa [x, dest, hb] using he
        have : z = s := by unfold up at hh; omega
        exact this ▸ g.cur_mem
      · have hh : up z = s / 2 := by simpa [x, dest, hb] using he
        obtain ⟨a, ha, has, hl, hr⟩ := g.anchor
        have e : z = a / 2 := by unfold up at hh; omega
        rw [e]
        exact g.past_down a ha (by omega)
    · exact finish (g.past_up z hz hv).1
  · by_cases hb : s / 2 ∈ V
    · refine ⟨s, Finset.mem_insert_of_mem g.cur_mem, ?_, ?_, ?_⟩
      all_goals simp only [x, dest, if_pos hb, up] at *; omega
    · obtain ⟨a, ha, has, hl, hr⟩ := g.anchor
      have ha' : a / 2 ∈ V := g.past_down a ha (by omega)
      have ex : x = s / 2 := by simp [x, dest, hb]
      have hh : a / 2 ≠ x := fun e => hn (e ▸ ha')
      exact ⟨a / 2, Finset.mem_insert_of_mem ha', by omega, by omega, by omega⟩

lemma good_state (t : ℕ) : Good (state t).1 (state t).2 := by
  induction t with
  | zero => exact good_initial
  | succ t ih => exact good_next ih

def pos (t : ℕ) : ℕ := (state t).1

def hist (t : ℕ) : Finset ℕ := (state t).2

lemma pos_step (t : ℕ) : pos (t + 1) = dest (pos t) (hist t) := rfl
lemma hist_step (t : ℕ) : hist (t + 1) = insert (pos (t + 1)) (hist t) := rfl
lemma pos_pos (t : ℕ) : 0 < pos t := (good_state t).pos
lemma pos_fresh (t : ℕ) : pos (t + 1) ∉ hist t := by
  rw [pos_step]
  exact next_new (good_state t)

lemma bridge (t : ℕ) : ∃ V, walk t = some (pos t - 1, V) ∧
    ∀ a, a ∈ V ↔ a + 1 ∈ hist t := by
  induction t with
  | zero =>
    refine ⟨{0}, rfl, ?_⟩
    intro a
    change _ ↔ a + 1 ∈ ({0, 1} : Finset ℕ)
    simp
  | succ t ih =>
    obtain ⟨V, hV, hmem⟩ := ih
    have hp := pos_pos t
    have hp' := pos_pos (t + 1)
    have hn := pos_fresh t
    have hu : pos t - 1 + ((pos t - 1) / 2 + 1) = up (pos t) - 1 := by unfold up; omega
    have hd : (pos t - 1) / 2 + 1 ≤ pos t - 1 ↔ 0 < pos t / 2 := by omega
    have he : pos t - 1 - ((pos t - 1) / 2 + 1) = pos t / 2 - 1 := by omega
    refine ⟨insert (pos (t + 1) - 1) V, ?_, ?_⟩
    · rw [walk, hV]
      let a := pos t - 1
      change (if a / 2 + 1 ≤ a ∧ a - (a / 2 + 1) ∉ V then
        some (a - (a / 2 + 1), insert (a - (a / 2 + 1)) V) else
        if a + (a / 2 + 1) ∉ V then some (a + (a / 2 + 1), insert (a + (a / 2 + 1)) V) else none) = _
      dsimp only [a]
      simp only [hu, hd, he]
      by_cases hb : pos t / 2 ∈ hist t
      · have hf : pos (t + 1) = up (pos t) := by simp [pos_step, dest, hb]
        rw [← hf]
        have hnew : pos (t + 1) - 1 ∉ V := by
          rw [hmem, Nat.sub_add_cancel (by omega : 1 ≤ pos (t + 1))]
          exact hn
        have hback : ¬(0 < pos t / 2 ∧ pos t / 2 - 1 ∉ V) := by
          rintro ⟨h, hv⟩
          apply hv
          rw [hmem, Nat.sub_add_cancel (by omega : 1 ≤ pos t / 2)]
          exact hb
        rw [if_neg hback, if_pos hnew]
      · have hf : pos (t + 1) = pos t / 2 := by simp [pos_step, dest, hb]
        have h : 0 < pos t / 2 := by omega
        have hv : pos t / 2 - 1 ∉ V := by
          rw [hmem, Nat.sub_add_cancel (by omega : 1 ≤ pos t / 2)]
          exact hb
        rw [if_pos ⟨h, hv⟩, hf]
    · intro a
      rw [hist_step, Finset.mem_insert, Finset.mem_insert, hmem]
      have hh : a = pos (t + 1) - 1 ↔ a + 1 = pos (t + 1) := by omega
      rw [hh]

lemma hist_mono : Monotone hist := by
  apply monotone_nat_of_le_succ
  intro t
  rw [hist_step]
  exact Finset.subset_insert ..

lemma pos_inj : Function.Injective pos := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij e
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact pos_fresh j (e ▸ hist_mono (by omega : i ≤ j) (good_state i).cur_mem)

lemma hist_vis (t m : ℕ) (hm : m ∈ hist t) : m = 0 ∨ ∃ i, pos i = m := by
  induction t with
  | zero =>
    change m ∈ ({0, 1} : Finset ℕ) at hm
    simp at hm
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
  | succ t ih =>
    rw [hist_step, Finset.mem_insert] at hm
    exact hm.elim (fun h => Or.inr ⟨t+1, h.symm⟩) ih

lemma vis_div {m : ℕ} (hm : ∃ i, pos i = m) (hp : 0 < m / 2) : ∃ i, pos i = m / 2 := by
  obtain ⟨t, rfl⟩ := hm
  have hm : pos t ∈ hist (t+1) := hist_mono (Nat.le_succ t) (good_state t).cur_mem
  have hd := (good_state (t+1)).past_down _ hm (pos_inj.ne (by omega : t ≠ t+1))
  exact (hist_vis _ _ hd).resolve_left (by omega)

lemma vis_pow {m : ℕ} (hm : ∃ i, pos i = m) (k : ℕ) (hp : 0 < m / 2^k) :
    ∃ i, pos i = m / 2^k := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hp ⊢
    exact vis_div (ih (by omega)) hp

lemma pos_large (M : ℕ) : ∃ N, ∀ t ≥ N, M ≤ pos t := by
  classical
  let S := (Finset.range M).filter (fun m => ∃ t, pos t = m)
  let f : ℕ → ℕ := fun m => if h : ∃ t, pos t = m then Nat.find h else 0
  refine ⟨S.sup f + 1, fun t ht => ?_⟩
  by_contra! h
  have hm : pos t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, ⟨t,rfl⟩⟩
  have hft : f (pos t) = t := by
    unfold f
    split
    · exact pos_inj (Nat.find_spec ‹∃ j, pos j = pos t›)
    · exact False.elim (‹¬ ∃ j, pos j = pos t› ⟨t,rfl⟩)
  have hsup := Finset.le_sup (f := f) hm
  omega

lemma up_exists (t : ℕ) : ∃ d : ℕ, pos (t+d) / 2 ∈ hist (t+d) := by
  by_contra! h
  have hl (d : ℕ) : pos (t+d) + d ≤ pos t := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := pos_step (t+d)
      rw [dest, if_neg (h d)] at hs
      have hp := pos_pos (t+d)
      change pos (t + (d + 1)) + (d + 1) ≤ pos t
      rw [← Nat.add_assoc t d 1, hs]
      omega
  have := hl (pos t + 1)
  omega

def delay (t : ℕ) : ℕ := Nat.find (up_exists t)

def times : ℕ → ℕ
  | 0 => 0
  | k+1 => let t := times k; t + delay t + 1

lemma times_ge (k : ℕ) : k ≤ times k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [times]; omega

lemma block (t : ℕ) : let d := delay t
    pos (t+d+1) = up (pos (t+d)) ∧ pos (t+d) = pos t / 2^d := by
  dsimp only
  let d := delay t
  change pos (t+d+1) = up (pos (t+d)) ∧ pos (t+d) = pos t / 2^d
  constructor
  · have hmem : pos (t+d) / 2 ∈ hist (t+d) := Nat.find_spec (up_exists t)
    rw [pos_step, dest, if_pos hmem]
  · suffices H : ∀ j ≤ d, pos (t+j) = pos t / 2^j by exact H d le_rfl
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hh := pos_step (t+j)
      have hnot : pos (t+j) / 2 ∉ hist (t+j) :=
        Nat.find_min (up_exists t) (by omega : j < d)
      rw [dest, if_neg hnot, ih (by omega), Nat.div_div_eq_div_mul, ← pow_succ] at hh
      exact hh

lemma irr : Irrational (Real.log (3 / 2) / Real.log 2) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
  have hqn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq0)
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def, div_eq_div_iff hd h2.ne', Real.log_div (by norm_num) (by norm_num)] at hq
  have he : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hqn]
  have hl : Real.log ((3 : ℝ)^q.den) = Real.log ((2 : ℝ)^(q.den + q.num.natAbs)) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, he]
    nlinarith
  have hh := Real.log_injOn_pos (by change 0 < (3 : ℝ)^q.den; positivity : (3 : ℝ)^q.den ∈ Ioi 0)
    (by change 0 < (2 : ℝ)^(q.den + q.num.natAbs); positivity : (2 : ℝ)^(q.den + q.num.natAbs) ∈ Ioi 0) hl
  have heq : (3 : ℕ)^q.den = 2^(q.den + q.num.natAbs) := by exact_mod_cast hh
  have hdvd : 3 ∣ (2 : ℕ)^(q.den + q.num.natAbs) := by
    rw [← heq]
    exact dvd_pow_self _ q.den_nz
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd)

lemma generic (b : ℕ → ℝ) (p : ℝ) (hp : 0 < p) :
    ∃ x : ℝ, ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ k ≥ N, ∃ z : ℤ, |b k + z * p - x| < ε := by
  let f : ℕ → ℝ := fun k => b k - (⌊b k / p⌋ : ℤ) * p
  have hf (k) : f k ∈ Icc 0 p := by
    have hl := (le_div_iff₀ hp).mp (Int.floor_le (b k / p))
    have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (b k / p))
    change 0 ≤ f k ∧ f k ≤ p
    dsimp [f]
    constructor <;> nlinarith
  obtain ⟨x, hx, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq (x := f) hf
  refine ⟨x, fun N ε hε => ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht ε hε
  let j := max K N
  have hα : dist (f (ψ j)) x < ε := hK j (le_max_left ..)
  refine ⟨ψ j, (le_max_right ..).trans (hψ.id_le j), -⌊b (ψ j) / p⌋, ?_⟩
  rw [Real.dist_eq] at hα
  push_cast
  simpa [f, sub_eq_add_neg, neg_mul] using hα

lemma dense_stabilizer (a p : ℝ) (h : Irrational (a/p))
    (C : Set ℝ) (hc : IsClosed C) (hne : C.Nonempty)
    (ha : ∀ x ∈ C, x+a ∈ C ∧ x-a ∈ C) (hp : ∀ x ∈ C, x+p ∈ C ∧ x-p ∈ C) : C = univ := by
  let G : AddSubgroup ℝ :=
    { carrier := {r | ∀ x ∈ C, x + r ∈ C ∧ x - r ∈ C}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy z hz
        constructor
        · simpa [add_assoc] using (hy (z+x) (hx z hz).1).1
        · simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hy (z-x) (hx z hz).2).2
      neg_mem' := by
        intro x hx z hz
        simpa [sub_eq_add_neg, and_comm] using hx z hz }
  have hG : AddSubgroup.closure {a,p} ≤ G := (AddSubgroup.closure_le G).mpr (by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hp)
  have hd := dense_addSubgroupClosure_pair_iff.mpr h
  obtain ⟨x,hx⟩ := hne
  have hcl : IsClosed ((fun y : ℝ => x+y) ⁻¹' C) := hc.preimage (continuous_const.add continuous_id)
  have hr : closure (↑(AddSubgroup.closure {a,p}) : Set ℝ) ⊆ (fun y : ℝ => x+y) ⁻¹' C :=
    closure_minimal (fun y hy => (hG hy x hx).1) hcl
  rw [hd.closure_eq] at hr
  apply eq_univ_of_forall
  intro y
  have hh := hr (mem_univ (y-x))
  change x + (y - x) ∈ C at hh
  simpa [add_comm x] using hh

def lims (b : ℕ → ℝ) (p : ℝ) : Set ℝ :=
  {x | ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ k ≥ N, ∃ z : ℤ, |b k + z * p - x| < ε}

lemma lims_closed (b : ℕ → ℝ) (p : ℝ) : IsClosed (lims b p) := by
  have he : lims b p = ⋂ N : ℕ, closure {y : ℝ | ∃ k ≥ N, ∃ z : ℤ, b k + z*p = y} := by
    ext x
    simp only [lims, mem_ofPred_eq, mem_iInter, Metric.mem_closure_iff, Real.dist_eq]
    constructor
    · intro h N ε hε
      obtain ⟨k,hk,z,hz⟩ := h N ε hε
      exact ⟨b k + z*p, ⟨k,hk,z,rfl⟩, by simpa [abs_sub_comm] using hz⟩
    · intro h N ε hε
      obtain ⟨y,⟨k,hk,z,rfl⟩, hy⟩ := h N ε hε
      exact ⟨k,hk,z, by simpa [abs_sub_comm] using hy⟩
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_closure)

lemma lims_all (b : ℕ → ℝ) (p a : ℝ) (hp : 0 < p) (ha : Irrational (a/p))
    (he : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∃ d : ℤ, |b (k+1) + d*p - b k - a| < ε) :
    lims b p = univ := by
  apply dense_stabilizer a p ha (lims b p) (lims_closed b p) (generic b p hp)
  · intro x hx
    change ∀ N ε, 0 < ε → ∃ k ≥ N, ∃ z : ℤ, |b k + z*p - x| < ε at hx
    constructor
    · intro N ε hε
      obtain ⟨M,hM⟩ := he (ε/2) (by positivity)
      obtain ⟨k,hk,z,hz⟩ := hx (max N M) (ε/2) (by positivity)
      obtain ⟨d,hd⟩ := hM k ((le_max_right ..).trans hk)
      refine ⟨k+1, by omega, z+d, ?_⟩
      rw [Int.cast_add]
      rw [abs_lt] at hz hd ⊢
      constructor <;> linarith [hz.1,hz.2,hd.1,hd.2]
    · intro N ε hε
      obtain ⟨M,hM⟩ := he (ε/2) (by positivity)
      obtain ⟨k,hk,z,hz⟩ := hx (max N M + 1) (ε/2) (by positivity)
      have hk' : k-1+1 = k := by omega
      obtain ⟨d,hd⟩ := hM (k-1) (by omega)
      rw [hk'] at hd
      refine ⟨k-1, by omega, z-d, ?_⟩
      rw [Int.cast_sub]
      rw [abs_lt] at hz hd ⊢
      constructor <;> linarith [hz.1,hz.2,hd.1,hd.2]
  · intro x hx
    constructor
    · intro N ε hε
      obtain ⟨k,hk,z,hz⟩ := hx N ε hε
      refine ⟨k,hk,z+1, ?_⟩
      convert hz using 2
      push_cast
      ring
    · intro N ε hε
      obtain ⟨k,hk,z,hz⟩ := hx N ε hε
      refine ⟨k,hk,z-1, ?_⟩
      convert hz using 2
      push_cast
      ring

lemma step_bound (s h d : ℕ) (hh : 0 < h) (hs : s / 2^d = h) :
    |Real.log (up h : ℝ) + (d : ℝ) * Real.log 2 - Real.log s - Real.log (3/2)| ≤ 2 / (h : ℝ) := by
  have hp : (0:ℝ) < (2:ℝ)^d := by positivity
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  have hs₁ : (h : ℝ) * (2:ℝ)^d ≤ s := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2^d)).mp (le_of_eq hs.symm)
  have hs₂ : (s : ℝ) ≤ ((h : ℝ)+1) * (2 : ℝ)^d := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mp (by omega : s / 2^d < h+1)).le
  have hs₀ : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs₁
  have hu₁ : (3:ℝ) * h ≤ 2 * (up h : ℝ) := by
    exact_mod_cast (show 3*h ≤ 2*up h from by unfold up; omega)
  have hu₂ : 2 * (up h : ℝ) ≤ 3*h+1 := by
    exact_mod_cast (show 2*up h ≤ 3*h+1 from by unfold up; omega)
  have hu₀ : (0:ℝ) < up h := by linarith
  let r : ℝ := (s : ℝ) / ((h : ℝ) * (2:ℝ)^d)
  let q : ℝ := (up h : ℝ) / ((3/2:ℝ) * h)
  have hr₁ : 1 ≤ r := by dsimp [r]; rwa [le_div_iff₀ (by positivity), one_mul]
  have hq₁ : 1 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hr₂ : r ≤ 1 + 1 / h := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    have he : (1 + 1 / (h : ℝ)) * ((h : ℝ) * (2:ℝ)^d) = ((h : ℝ)+1) * (2:ℝ)^d := by
      field_simp
    rw [he]
    exact hs₂
  have hq₂ : q ≤ 1 + 1 / h := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    have he : (1 + 1 / (h : ℝ)) * ((3/2:ℝ) * h) = (3/2:ℝ) * (h+1) := by field_simp
    rw [he]
    linarith
  have hrl := Real.log_nonneg hr₁
  have hql := Real.log_nonneg hq₁
  have hru := (Real.log_le_sub_one_of_pos (by linarith : 0 < r)).trans (by linarith : r-1 ≤ 1/h)
  have hqu := (Real.log_le_sub_one_of_pos (by linarith : 0 < q)).trans (by linarith : q-1 ≤ 1/h)
  have hrlg : Real.log r = Real.log s - (Real.log h + (d:ℝ)*Real.log 2) := by
    dsimp [r]
    rw [Real.log_div hs₀.ne' (by positivity), Real.log_mul hr.ne' hp.ne', Real.log_pow]
  have hqlg : Real.log q = Real.log (up h : ℝ) - (Real.log (3/2) + Real.log h) := by
    dsimp [q]
    rw [Real.log_div hu₀.ne' (by positivity), Real.log_mul (by norm_num) hr.ne']
  have he : Real.log (up h : ℝ) + (d : ℝ) * Real.log 2 - Real.log s - Real.log (3/2) =
      Real.log q - Real.log r := by rw [hrlg, hqlg]; ring
  rw [he, abs_le, show 2 / (h:ℝ) = 1 / (h:ℝ) + 1 / (h:ℝ) by ring]
  constructor <;> linarith only [hrl,hql,hru,hqu]

lemma in_cone (s m : ℕ) (hs : 0 < s) (hm : 0 < m) (z : ℤ)
    (hl : Real.log m < Real.log s + z * Real.log 2)
    (hr : Real.log s + z * Real.log 2 < Real.log ((m:ℝ)+1)) : ∃ d : ℕ, s / 2^d = m := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcmp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : Real.log x < Real.log y) : x < y :=
    (Real.strictMonoOn_log.lt_iff_lt hx hy).mp h
  cases z with
  | ofNat d =>
    change Real.log m < Real.log s + (d:ℝ) * Real.log 2 at hl
    change Real.log s + (d:ℝ) * Real.log 2 < Real.log ((m:ℝ)+1) at hr
    rw [← Real.log_pow, ← Real.log_mul hs'.ne' (by positivity)] at hl hr
    have ha := hcmp _ _ hm' (by positivity) hl
    have hb := hcmp _ _ (by positivity) (by positivity) hr
    have ha' : m < s * 2^d := by exact_mod_cast ha
    have hb' : s * 2^d < m+1 := by exact_mod_cast hb
    omega
  | negSucc d =>
    let e := d+1
    have he : ((Int.negSucc d : ℤ) : ℝ) = -(e : ℝ) := by simp [e, Int.cast_negSucc]
    rw [he, neg_mul, ← sub_eq_add_neg, ← Real.log_pow, ← Real.log_div hs'.ne' (by positivity)] at hl hr
    have hpos : 0 < (s:ℝ) / (2:ℝ)^e := by positivity
    have ha := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^e)).mp (hcmp _ _ hm' hpos hl)
    have hb := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^e)).mp (hcmp _ _ hpos (by positivity) hr)
    have ha' : m * 2^e ≤ s := by exact_mod_cast ha.le
    have hb' : s < (m+1) * 2^e := by exact_mod_cast hb
    refine ⟨e, le_antisymm ?_ ?_⟩
    · have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^e)).mpr hb'
      omega
    · exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2^e)).mpr ha'

lemma every_pos (m : ℕ) (hm : 0 < m) : ∃ t, pos t = m := by
  let b : ℕ → ℝ := fun k => Real.log (pos (times k))
  have hAll : lims b (Real.log 2) = univ := by
    apply lims_all b (Real.log 2) (Real.log (3/2)) (Real.log_pos (by norm_num)) irr
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N, hN⟩ := pos_large M
    refine ⟨N, fun k hk => ?_⟩
    let t := times k
    let d := delay t
    let h := pos (t+d)
    have hb : pos (t+d+1) = up h ∧ h = pos t / 2^d := block t
    have hh : 0 < h := pos_pos _
    have hMh : M ≤ h := hN _ (by have ht : k ≤ t := times_ge k; omega)
    have hr : (2 / ε : ℝ) < h := hM.trans_le (by exact_mod_cast hMh)
    have hr' : (2 / (h : ℝ)) < ε := by
      apply (div_lt_iff₀ (by exact_mod_cast hh : (0:ℝ) < h)).mpr
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hr
    refine ⟨(d : ℤ), ?_⟩
    simp only [Int.cast_natCast, b, times]
    change |Real.log (pos (t+d+1)) + (d : ℝ) * Real.log 2 - Real.log (pos t) - Real.log (3/2)| < ε
    rw [hb.1]
    exact (step_bound (pos t) h d hh hb.2.symm).trans_lt hr'
  let lo := Real.log (m : ℝ)
  let hi := Real.log ((m : ℝ) + 1)
  have hlt : lo < hi := Real.log_lt_log (by exact_mod_cast hm) (by linarith)
  let c := (lo + hi) / 2
  have hc : c ∈ lims b (Real.log 2) := by rw [hAll]; trivial
  obtain ⟨k, _, z, hz⟩ := hc 0 ((hi-lo)/2) (by linarith)
  rw [abs_lt] at hz
  have hl : lo < b k + z * Real.log 2 := by dsimp [c] at hz; linarith [hz.1]
  have hr : b k + z * Real.log 2 < hi := by dsimp [c] at hz; linarith [hz.2]
  obtain ⟨d, hd⟩ := in_cone (pos (times k)) m (pos_pos _) hm z hl hr
  have hp : 0 < pos (times k) / 2^d := hd.symm ▸ hm
  simpa only [hd] using vis_pow ⟨times k, rfl⟩ d hp


open OMA.S_oeis_a359008

private lemma walkState_succ (t : ℕ) :
    walkState (t + 1) =
      (greedyNext (walkState t).1 (walkState t).2, insert (walkState t).1 (walkState t).2) := by
  unfold walkState
  rw [Function.iterate_succ_apply']

private lemma syncWalk (t : ℕ) :
    walk t = some ((walkState t).1, insert (walkState t).1 (walkState t).2) ∧
      0 ∈ (walkState t).2 ∧
      ∀ j, j < t → ¬ blockedAt (walkState j).1 (walkState j).2 := by
  induction t with
  | zero => exact ⟨rfl, Finset.mem_singleton_self _, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ t ih =>
    obtain ⟨hw, hz, hprev⟩ := ih
    have hstep := walkState_succ t
    have hnonstop : walk (t + 1) ≠ none := by
      obtain ⟨V, hV, _⟩ := bridge (t + 1)
      rw [hV]
      exact Option.some_ne_none _
    rcases hstate : walkState t with ⟨p, W⟩
    rw [hstate] at hw hz hstep
    change 0 ∈ W at hz
    have hback : backward p ∈ insert p W ↔ backward p ∈ W := by
      rw [Finset.mem_insert]
      refine ⟨?_, Or.inr⟩
      rintro (hp | hp)
      · have hpz : p = 0 := by unfold backward label at hp; omega
        simpa [hpz, backward, label] using hz
      · exact hp
    have hwstep : walk (t + 1) =
        if label p ≤ p ∧ backward p ∉ insert p W then
          some (backward p, insert (backward p) (insert p W))
        else if forward p ∉ insert p W then
          some (forward p, insert (forward p) (insert p W))
        else none := by
      rw [walk, hw]
      rfl
    have hcurrent : ¬ blockedAt p W := by
      intro ⟨hb, hf⟩
      have hb' := hback.mpr hb
      have hf' : forward p ∈ insert p W := Finset.mem_insert_of_mem hf
      apply hnonstop
      rw [hwstep, if_neg (fun h => h.2 hb'), if_neg (not_not_intro hf')]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hb : backward p ∈ W
      · have hb' := hback.mpr hb
        have hf : forward p ∉ insert p W := by
          intro h
          apply hnonstop
          rw [hwstep, if_neg (fun h => h.2 hb'), if_neg (not_not_intro h)]
        rw [hstep, hwstep, if_neg (fun h => h.2 hb'), if_pos hf]
        simp only [greedyNext, if_pos hb]
      · have hp : 0 < p := by
          by_contra! h
          have hpz : p = 0 := by omega
          exact hb (by simpa [hpz, backward, label] using hz)
        have hl : label p ≤ p := by unfold label; omega
        have hb' : backward p ∉ insert p W := fun h => hb (hback.mp h)
        rw [hstep, hwstep, if_pos ⟨hl, hb'⟩]
        simp only [greedyNext, if_neg hb]
    · rw [hstep]
      exact Finset.mem_insert_of_mem hz
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hprev _ hj
      · simpa only [hstate] using hcurrent

end Sidewalk359008

theorem OMA.solution : type_of% @OMA.S_oeis_a359008.main := by
  intro n
  obtain ⟨t, ht⟩ := Sidewalk359008.every_pos (n + 1) (by omega)
  obtain ⟨V, hV, _⟩ := Sidewalk359008.bridge t
  obtain ⟨hwalk, _, hblock⟩ := Sidewalk359008.syncWalk t
  have hpos := congrArg (fun o : Option (ℕ × Finset ℕ) => o.map Prod.fst) (hwalk.symm.trans hV)
  simp only [Option.map_some] at hpos
  exact ⟨t, hblock, (Option.some.inj hpos).trans (by omega)⟩
