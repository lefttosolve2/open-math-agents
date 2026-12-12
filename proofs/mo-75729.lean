import OMAStatements.S_mo_75729
import Mathlib

/-!
First take differences at growing factorial offsets. A periodic tail
then becomes an eventually zero sequence. Next superimpose periodic
masks, one for each site in a fixed enumeration of the plane. Mask i
is true at site i and false at every earlier site. This second change
is triangular just like the first, so both have finite prefix inverses.
A finite combination of masks has a common spatial period. The Life
update preserves it, so only finitely many states can occur.
-/

open OMA.S_mo_75729
namespace Life
open Filter Topology

def lower (r : ℕ → Tape → Bool) : Prop :=
  ∀ i x y, (∀ j, j < i → x j = y j) → r i x = r i y

theorem prefix_lt (r : ℕ → Tape → Bool) (y : Tape) {i n : ℕ} (h : i < n) :
    prefixBits r y n i = unpack r y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixBits]
    dsimp only
    split
    next h => subst n; rfl
    next => exact ih (by omega)

theorem tri_unpack {r : ℕ → Tape → Bool} (hr : lower r) (y : Tape) :
    tri r (unpack r y) = y := by
  funext i
  have e := hr i (prefixBits r y i) (unpack r y) (fun _ hj => prefix_lt r y hj)
  change (y i ^^ r i (prefixBits r y i) ^^ r i (unpack r y)) = y i
  rw [e]
  simp

theorem tri_inj {r : ℕ → Tape → Bool} (hr : lower r) : Function.Injective (tri r) := by
  intro x y he
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := congrFun he i
    unfold tri at e
    rw [hr i x y ih] at e
    exact Bool.xor_left_inj.mp e

theorem homeo {r : ℕ → Tape → Bool} (hr : lower r) :
    ∃ h : Tape ≃ₜ Tape, ⇑h = tri r ∧ ⇑h.symm = unpack r := by
  let e : Tape ≃ Tape :=
    ⟨tri r,unpack r,fun x => tri_inj hr (tri_unpack hr (tri r x)),tri_unpack hr⟩
  have h : Continuous (tri r) := by
    apply continuous_pi
    intro i
    rw [continuous_iff_continuousAt]
    intro x
    apply Filter.EventuallyEq.continuousAt (y := tri r x i)
    have hs : ∀ᶠ y : Tape in 𝓝 x, ∀ j ∈ Set.Iic i, y j = x j := by
      rw [eventually_all_finite (Set.finite_Iic _)]
      intro j _
      have hc : Continuous (fun y : Tape => y j) := continuous_apply _
      exact (hc.isOpen_preimage {x j} (isOpen_discrete _)).mem_nhds (show x j ∈ ({x j} : Set Bool) from rfl)
    filter_upwards [hs] with y hy
    unfold tri
    rw [hr i y x (fun j hj => hy j hj.le),hy i (Set.mem_Iic.mpr le_rfl)]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) h,rfl,rfl⟩


theorem grid_cont : Continuous grid := continuous_pi fun _ => continuous_apply _

theorem grid_inv (x : Tape) : flatten (grid x) = x := by
  funext i
  simp only [grid,flatten,site,Denumerable.encode_ofNat]

theorem flatten_inv (x : Board) : grid (flatten x) = x := by
  funext p
  simp only [grid,flatten,site,Denumerable.ofNat_encode]

theorem blend_congr (x y : Tape) (p : Plane) (n : ℕ)
    (h : ∀ i, i < n → x i = y i) : blend x p n = blend y p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blend,blend,h n (by omega),ih (fun i hi => h i (by omega))]

theorem mask_lower : lower mask := fun i x y h => blend_congr x y _ i h

private theorem coord_eq {a b : ℤ} {n : ℕ}
    (h : (b-a).natAbs < n) (he : a ≡ b [ZMOD (n:ℤ)]) : a = b := by
  have hd := Int.natAbs_dvd_natAbs.mpr he.dvd
  rw [Int.natAbs_natCast] at hd
  by_contra hn
  exact h.not_ge (Nat.le_of_dvd (by omega) hd)

private theorem separate (j i : ℕ) (h : j < i) :
    ¬ ((site j).1 ≡ (site i).1 [ZMOD (span i:ℤ)] ∧
       (site j).2 ≡ (site i).2 [ZMOD (span i:ℤ)]) := by
  intro hh
  have hb : ((site i).1 - (site j).1).natAbs + ((site i).2 - (site j).2).natAbs < span i := by
    unfold span
    rw [add_comm 1]
    exact Nat.lt_succ_of_le (Finset.single_le_sum
      (f := fun k => ((site i).1 - (site k).1).natAbs + ((site i).2 - (site k).2).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h))
  have he : site j = site i :=
    Prod.ext (coord_eq (by omega) hh.1) (coord_eq (by omega) hh.2)
  have e := congrArg Encodable.encode he
  simp only [site,Denumerable.encode_ofNat] at e
  omega

private theorem blend_after (x : Tape) (j n : ℕ) (h : j < n) :
    blend x (site j) n = tri mask x j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hl
    · subst n
      simp [blend,tri,mask]
    · rw [blend]
      rw [if_neg (separate j n hl),Bool.false_xor,ih hl]

theorem blend_grid (x : Tape) (N : ℕ) (hx : ∀ i, N ≤ i → x i = false) (p : Plane) :
    grid (tri mask x) p = blend x p N := by
  let j := Encodable.encode p
  have ep : p = site j := (Denumerable.ofNat_encode p).symm
  have stable : ∀ k : ℕ, blend x p (N+k) = blend x p N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,blend,ih]
      simp [hx (N+k) (by omega)]
  rw [← stable (j+1)]
  change tri mask x j = _
  calc
    _ = blend x (site j) (N+(j+1)) := (blend_after x j _ (by omega)).symm
    _ = _ := by rw [← ep]

theorem period_pos (N : ℕ) : 0 < period N :=
  Finset.prod_pos fun i _ => by unfold span; omega

theorem blend_period (x : Tape) (N : ℕ) (hx : ∀ i, N ≤ i → x i = false) :
    periodic (period N) (grid (tri mask x)) := by
  intro p q hp hq
  rw [blend_grid x N hx p,blend_grid x N hx q]
  suffices ∀ n, n ≤ N → blend x p n = blend x q n from this N le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : (span n:ℤ) ∣ (period N:ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem span (Finset.mem_range.mpr (show n < N by omega))
    have h₁ := Int.ModEq.of_dvd hd hp
    have h₂ := Int.ModEq.of_dvd hd hq
    rw [blend,blend,ih (by omega)]
    simp only [Int.ModEq] at h₁ h₂ ⊢
    simp only [h₁,h₂]
    rfl

theorem game_cont : Continuous game := by
  apply continuous_pi
  intro p
  exact (continuous_of_discreteTopology (f := rule)).comp
    ((continuous_apply p).prodMk (continuous_pi fun i => continuous_apply (p + offset i)))

private lemma game_periodic {M : ℕ} {y : Board} (h : periodic M y) :
    periodic M (game y) := by
  intro p q hx hy
  have hv : (fun i => y (p + offset i)) = fun i => y (q + offset i) := by
    funext i
    exact h _ _ (hx.add_right _) (hy.add_right _)
  unfold game
  rw [h p q hx hy, hv]

private def tile (M : ℕ) (y : Board) : Fin M × Fin M → Bool :=
  fun a => y ((a.1.val : ℤ), (a.2.val : ℤ))

private lemma repr_coord (M : ℕ) (hM : 0 < M) (z : ℤ) :
    ∃ i : Fin M, z ≡ (i.val : ℤ) [ZMOD (M:ℤ)] := by
  have hn : 0 < (M : ℤ) := by exact_mod_cast hM
  have h₀ := Int.emod_nonneg z hn.ne'
  have h₁ := Int.emod_lt_of_pos z hn
  refine ⟨⟨(z % M).toNat, by omega⟩, ?_⟩
  change z % (M:ℤ) = (↑(z % (M:ℤ)).toNat : ℤ) % (M:ℤ)
  rw [Int.toNat_of_nonneg h₀, Int.emod_emod]

private lemma tile_ext (M : ℕ) (hM : 0 < M) {x y : Board}
    (hx : periodic M x) (hy : periodic M y) (he : tile M x = tile M y) : x = y := by
  funext p
  obtain ⟨i, hi⟩ := repr_coord M hM p.1
  obtain ⟨j, hj⟩ := repr_coord M hM p.2
  let q : Plane := (i.val, j.val)
  rw [hx p q hi hj, hy p q hi hj]
  exact congrFun he (i,j)

theorem recurrence (M : ℕ) (hM : 0 < M) (y : Board) (h : periodic M y) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2^(M*M) ∧ game^[i] y = game^[j] y := by
  have hp : ∀ n : ℕ, periodic M (game^[n] y) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact game_periodic ih
  let f : Fin (2^(M*M)+1) → Fin M × Fin M → Bool := fun i => tile M (game^[i.val] y)
  have no : ¬Function.Injective f := by
    intro hfi
    have hc := Fintype.card_le_of_injective f hfi
    simp at hc
  unfold Function.Injective at no
  push Not at no
  obtain ⟨i,j,he,ne⟩ := no
  have hh := tile_ext M hM (hp i.val) (hp j.val) he
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hh⟩
  · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, hh.symm⟩
theorem lag_lower : lower lag := by
  intro i x y h
  unfold lag
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg hi, if_neg hi]
    exact h _ (Nat.sub_lt (Nat.pos_of_ne_zero hi) (Nat.factorial_pos _))

/-- For large i the factorial is divisible by the period, and both indices
are in the periodic tail because the distance is at most half of i. -/
theorem lag_finite (x : Tape) (n p : ℕ) (hp : 0 < p) (hper : ∀ i, n ≤ i → x (i+p) = x i) :
    ∀ i, 2*n + p + 2*p.factorial ≤ i → tri lag x i = false := by
  intro i hi
  have hpi : p ≤ i := by omega
  have hfac : 2 * p.factorial ≤ i := by omega
  have hidx : p ≤ lagIndex i :=
    Nat.le_findGreatest (P := fun k ↦ 2 * k.factorial ≤ i) hpi hfac
  have hlen : 2 * (lagIndex i).factorial ≤ i :=
    Nat.findGreatest_spec (P := fun k ↦ 2 * k.factorial ≤ i) hpi hfac
  let j := i - (lagIndex i).factorial
  have hj : n ≤ j := by unfold j; omega
  have hmulti (a : ℕ) : x (j + p * a) = x j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih]
  obtain ⟨a, ha⟩ := Nat.dvd_factorial hp hidx
  have he : j + p * a = i := by unfold j; omega
  have hx : x i = x j := he ▸ hmulti a
  change xor (x i) (lag i x) = false
  rw [hx, lag, if_neg (by omega : i ≠ 0)]
  exact Bool.xor_self _


theorem transform : ∃ h : Tape ≃ₜ Board, ⇑h = encode ∧ ⇑h.symm = decode := by
  obtain ⟨L,hl,il⟩ := homeo lag_lower
  obtain ⟨M,hm,im⟩ := homeo mask_lower
  let e : Tape ≃ Board := ⟨grid,flatten,grid_inv,flatten_inv⟩
  let G := Continuous.homeoOfEquivCompactToT2 (f := e) grid_cont
  refine ⟨L.trans (M.trans G),?_,?_⟩
  · funext x
    change grid (M (L x)) = _
    rw [hm,hl]; rfl
  · funext y
    change L.symm (M.symm (flatten y)) = _
    rw [il,im]; rfl

theorem transfer (S : Tape → Tape) (h : Tape ≃ₜ Board)
    (hc : ∀ x, h (S x) = game (h x)) (x : Tape) (t : ℕ) :
    h (S^[t] x) = game^[t] (h x) := by
  induction t with
  | zero => rfl
  | succ t ht => rw [Function.iterate_succ_apply',hc,ht,Function.iterate_succ_apply']

theorem cong_step (x : Tape) : encode (step x) = game (encode x) := by
  obtain ⟨h,hf,hb⟩ := transform
  rw [step,← hf,← hb,h.apply_symm_apply]

theorem continuous_step : Continuous step := by
  obtain ⟨h,hf,hb⟩ := transform
  have h1 : Continuous encode := hf ▸ h.continuous
  have h2 : Continuous decode := hb ▸ h.symm.continuous
  exact h2.comp (game_cont.comp h1)

theorem loop_bound (x : Tape) (n p : ℕ) (hp : 0 < p)
    (hper : ∀ i, n ≤ i → x (i+p) = x i) :
    ∃ i j : ℕ, i < j ∧ j ≤ bound n p ∧ step^[i] x = step^[j] x := by
  obtain ⟨h,hf,_⟩ := transform
  have hc : ∀ x, h (step x) = game (h x) := by rw [hf]; exact cong_step
  have hper' := blend_period _ _ (lag_finite x n p hp hper)
  obtain ⟨i,j,hij,hb,he⟩ := recurrence _ (period_pos _) _ hper'
  refine ⟨i,j,hij,hb,h.injective ?_⟩
  rw [transfer step h hc,transfer step h hc,hf]
  exact he

theorem shorten {x : Tape} {i j : ℕ} (hij : i < j) (h : step^[i] x = step^[j] x)
    (t : ℕ) : ∃ s, s < j ∧ step^[t] x = step^[s] x := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < j
    · exact ⟨t,ht,rfl⟩
    obtain ⟨s,hs,he⟩ := ih (t-j+i) (by omega)
    refine ⟨s,hs,?_⟩
    calc
      _ = step^[(t-j)+j] x := by rw [Nat.sub_add_cancel (le_of_not_gt ht)]
      _ = step^[(t-j)+i] x := by rw [Function.iterate_add_apply,← h,Function.iterate_add_apply]
      _ = _ := he

theorem reachable (x : Tape) (n p : ℕ) (hp : 0 < p)
    (hper : ∀ i, n ≤ i → x (i+p) = x i) (test : Tape → Bool) :
    reaches x n p test = true ↔ ∃ i, test (step^[i] x) = true := by
  simp only [reaches,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨t,ht⟩
    obtain ⟨i,j,hij,hb,he⟩ := loop_bound x n p hp hper
    obtain ⟨s,hs,heq⟩ := shorten hij he t
    exact ⟨s,hs.trans_le hb,heq ▸ ht⟩

theorem no_counter : ¬runsCounter step := by
  rintro ⟨x,read,time,⟨n,p,hp,hper⟩,hread⟩
  obtain ⟨i,j,hij,_,he⟩ := loop_bound x n p hp hper
  let f := fun t => read (step^[t] x)
  let k := 1 + ∑ t ∈ Finset.range j, f t
  obtain ⟨s,hs,hs'⟩ := shorten hij he (time k)
  have hk : f s = k := by unfold f; rw [← hs']; exact hread k
  have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
  unfold k at hk
  omega

theorem lift_observation (S : Tape → Tape) (h : Tape ≃ₜ Board)
    (hc : ∀ x, h (S x) = game (h x)) (e : ℕ → Board) (o : Board → ℕ) (a t : ℕ) :
    (o ∘ h) (S^[t] ((h.symm ∘ e) a)) = o (game^[t] (e a)) := by
  simp only [Function.comp_apply,transfer S h hc,h.apply_symm_apply]

end Life

open Life

theorem OMA.solution : type_of% @OMA.S_mo_75729.main := by
  refine ⟨?_,continuous_step,fun x n p hp hx =>
    ⟨loop_bound x n p hp hx,reachable x n p hp hx⟩,no_counter,lift_observation⟩
  obtain ⟨h,hf,hb⟩ := transform
  exact ⟨h,hf,hb,fun x => by rw [hf]; exact cong_step x⟩
