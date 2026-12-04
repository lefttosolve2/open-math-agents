import OMAStatements.S_mo_97282

-- Problem: MathOverflow 97282 (Bicycles and spanning trees of graphs; rotor-routing realization).
-- Upstream: statements/mo-97282.lean
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Self-contained combinatorial proof following Holroyd-Levine-Meszaros-Peres-Propp-Wilson (2008):
--   (1) Cyclic rotor orbits, graph Laplacian, and an explicit BFS superharmonic function.
--   (2) Multi-chip rotor-routing termination (superharmonic potential) and strict 1-step diamond confluence.
--   (3) Spanning-tree preservation and bijectivity of single-chip routing via the unicycle first-return bijection.
--   (4) Commuting action of Z^V factoring through the reduced Laplacian group.
--   (5) Combinatorial transitivity (maximal bounded firing + tree exit) and freeness (cycle-multiple firing counts).
--   (6) Identification of 2-torsion with half-bicycle cuts, freeness of bicycles, and XOR additivity.

open OMA.S_mo_97282

namespace MO97282Proof

section ListProd

variable {α G : Type*} [Group G]

/-- Ordered product of a function over a list, avoiding `CommMonoid` on `Equiv.Perm`. -/
def listProd (L : List α) (f : α → G) : G :=
  (L.map f).prod

lemma listProd_one (L : List α) : listProd L (fun _ => (1 : G)) = 1 := by
  induction L with
  | nil => rfl
  | cons a L => simp [listProd]

lemma listProd_comm_left (L : List α) (f : α → G) (x : G) (h : ∀ a ∈ L, Commute x (f a)) :
    Commute x (listProd L f) := by
  induction L with
  | nil => exact Commute.one_right x
  | cons a L ih =>
    simp only [listProd, List.map_cons, List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul_right (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma listProd_mul_of_comm (L : List α) (f g : α → G)
    (h : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (g b)) :
    listProd L (fun a => f a * g a) = listProd L f * listProd L g := by
  induction L with
  | nil => simp [listProd]
  | cons a L ih =>
    simp only [listProd, List.map_cons, List.prod_cons]
    have hL : listProd L (fun x => f x * g x) = listProd L f * listProd L g :=
      ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    change (f a * g a) * listProd L (fun x => f x * g x) =
      (f a * listProd L f) * (g a * listProd L g)
    rw [hL]
    have hc : Commute (g a) (listProd L f) :=
      (listProd_comm_left L f (g a) fun b hb =>
        (h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..)).symm)
    calc (f a * g a) * (listProd L f * listProd L g)
        = f a * ((g a * listProd L f) * listProd L g) := by group
      _ = f a * ((listProd L f * g a) * listProd L g) := by rw [hc.eq]
      _ = (f a * listProd L f) * (g a * listProd L g) := by group

lemma listProd_eq_single [DecidableEq α] {L : List α} (hnd : L.Nodup) {v : α} (hv : v ∈ L)
    (f : α → G) (h1 : ∀ w, w ≠ v → f w = 1) :
    listProd L f = f v := by
  induction L with
  | nil => cases hv
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [listProd, List.map_cons, List.prod_cons]
    by_cases hav : a = v
    · subst hav
      have hL : listProd L f = 1 := by
        have hfeq : L.map f = L.map (fun _ => (1 : G)) :=
          List.map_congr_left fun w hw => h1 w (fun heq => hnd.1 (heq ▸ hw))
        change (L.map f).prod = 1
        rw [hfeq]
        exact listProd_one L
      change f a * listProd L f = f a
      rw [hL, mul_one]
    · have hvL : v ∈ L := (List.mem_cons.mp hv).resolve_left (Ne.symm hav)
      change f a * listProd L f = f v
      rw [h1 a hav, one_mul]
      exact ih hnd.2 hvL

end ListProd

section Core

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
variable (root : V) (src : A → V) (rev next : Equiv.Perm A)

/-! ### 1. Graph adjacency, cyclic rotor orbits, and Laplacian -/

def Adj (u w : V) : Prop :=
  ∃ a : A, src a = u ∧ src (rev a) = w

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma adj_symm (hrev : ∀ a, rev (rev a) = a) {u w : V} (h : Adj src rev u w) :
    Adj src rev w u := by
  rcases h with ⟨a, ha1, ha2⟩
  exact ⟨rev a, ha2, by rw [hrev, ha1]⟩

def outDarts (v : V) : Finset A :=
  Finset.univ.filter (fun a => src a = v)

def deg (v : V) : ℕ :=
  (outDarts src v).card

omit [Fintype V] in
lemma mem_outDarts {v : V} {a : A} : a ∈ outDarts src v ↔ src a = v := by
  simp [outDarts]

omit [Fintype V] in
lemma nonempty_outDarts (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    {v : V} (hv : v ≠ root) : (outDarts src v).Nonempty := by
  have hc := hconn v
  cases hc with
  | refl => exact (hv rfl).elim
  | @tail u _ _ hstep =>
    rcases hstep with ⟨a, _, ha2⟩
    exact ⟨rev a, (mem_outDarts src).mpr ha2⟩

omit [Fintype V] in
lemma deg_pos (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    {v : V} (hv : v ≠ root) : 0 < deg src v :=
  Finset.card_pos.mpr (nonempty_outDarts root src rev hconn hv)

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma src_iterate_next (hsrc : ∀ a, src (next a) = src a) :
    ∀ n a, src (next^[n] a) = src a
  | 0, _ => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply', hsrc]
    exact src_iterate_next hsrc n a

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma iterate_next_eq_iff (m n : ℕ) (a : A) :
    next^[m + n] a = next^[m] a ↔ next^[n] a = a := by
  rw [Function.iterate_add_apply]
  exact (next.injective.iterate m).eq_iff

omit [Fintype V] [DecidableEq V] in
lemma exists_pos_period (a : A) : ∃ m : ℕ, 0 < m ∧ next^[m] a = a := by
  have hnot : ¬ Function.Injective (fun n : ℕ => next^[n] a) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hij, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : next^[i + (j - i)] a = next^[i] a := by
      rw [Nat.add_sub_of_le (le_of_lt hlt), hij.symm]
    exact (iterate_next_eq_iff next i (j - i) a).mp h1
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    have h1 : next^[j + (i - j)] a = next^[j] a := by
      rw [Nat.add_sub_of_le (le_of_lt hgt), hij]
    exact (iterate_next_eq_iff next j (i - j) a).mp h1

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma iterate_next_mod {m : ℕ} {a : A} (hm : next^[m] a = a) (n : ℕ) :
    next^[n] a = next^[n % m] a := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  suffices ∀ q, next^[m * q] a = a by rw [this]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm]

omit [Fintype V] in
lemma next_orbit_bij (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a : A) :
    next^[deg src (src a)] a = a ∧
    Set.BijOn (fun i : ℕ => next^[i] a) (Finset.range (deg src (src a)) : Set ℕ)
      (outDarts src (src a) : Set A) := by
  classical
  have hex := exists_pos_period next a
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : next^[m] a = a := (Nat.find_spec hex).2
  have hinj : Set.InjOn (fun i : ℕ => next^[i] a) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : next^[j - i] a = a := by
        apply (iterate_next_eq_iff next i (j - i) a).mp
        rw [Nat.add_sub_of_le (le_of_lt hlt), hij.symm]
      exact Nat.find_min hex (lt_of_le_of_lt (Nat.sub_le j i) hj) ⟨Nat.sub_pos_of_lt hlt, hper⟩
    · have hper : next^[i - j] a = a := by
        apply (iterate_next_eq_iff next j (i - j) a).mp
        rw [Nat.add_sub_of_le (le_of_lt hgt), hij]
      exact Nat.find_min hex (lt_of_le_of_lt (Nat.sub_le i j) hi) ⟨Nat.sub_pos_of_lt hgt, hper⟩
  have hmaps : Set.MapsTo (fun i : ℕ => next^[i] a) (Finset.range m : Set ℕ)
      (outDarts src (src a) : Set A) := by
    intro i _
    simp only [Finset.mem_coe, mem_outDarts]
    exact src_iterate_next src next hsrc i a
  have hsurj : Set.SurjOn (fun i : ℕ => next^[i] a) (Finset.range m : Set ℕ)
      (outDarts src (src a) : Set A) := by
    intro b hb
    simp only [Finset.mem_coe, mem_outDarts] at hb
    rcases hcyc a b hb.symm with ⟨n, rfl⟩
    refine ⟨n % m, ?_, (iterate_next_mod next hm_eq n).symm⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt n hm_pos
  have hbij : Set.BijOn (fun i : ℕ => next^[i] a) (Finset.range m : Set ℕ)
      (outDarts src (src a) : Set A) := ⟨hmaps, hinj, hsurj⟩
  have hcard : m = deg src (src a) := by
    have h1 := Finset.card_bij (fun i _ => next^[i] a)
      (fun i hi => hmaps hi) (fun i hi j hj h => hinj hi hj h)
      (fun b hb => by rcases hsurj hb with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
    simpa [deg] using h1
  rw [← hcard]
  exact ⟨hm_eq, hbij⟩

omit [Fintype V] in
lemma iterate_next_deg (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (a : A) :
    next^[deg src (src a)] a = a :=
  (next_orbit_bij src next hsrc hcyc a).1

omit [Fintype V] in
lemma iterate_next_eq_self_iff_dvd (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (a : A) (n : ℕ) :
    next^[n] a = a ↔ deg src (src a) ∣ n := by
  have ⟨hper, _, hinj, _⟩ := next_orbit_bij src next hsrc hcyc a
  constructor
  · intro hn
    have hpos : 0 < deg src (src a) :=
      Finset.card_pos.mpr ⟨a, (mem_outDarts src).mpr rfl⟩
    have hmod : next^[n % deg src (src a)] a = next^[0] a := by
      rw [← iterate_next_mod next hper n, hn, Function.iterate_zero_apply]
    have h0 : n % deg src (src a) = 0 :=
      hinj (by simp [Nat.mod_lt n hpos]) (by simp [hpos]) hmod
    exact Nat.dvd_of_mod_eq_zero h0
  · rintro ⟨q, rfl⟩
    rw [iterate_next_mod next hper, Nat.mul_mod_right, Function.iterate_zero_apply]

omit [Fintype V] in
lemma iterate_next_add_mul_deg (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (a : A) (k q : ℕ) :
    next^[k + q * deg src (src a)] a = next^[k] a := by
  rw [Function.iterate_add_apply]
  have hq : next^[q * deg src (src a)] a = a :=
    (iterate_next_eq_self_iff_dvd src next hsrc hcyc a _).mpr ⟨q, by ring⟩
  rw [hq]

omit [Fintype V] in
lemma sum_cycle_one {M : Type*} [AddCommMonoid M]
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a : A) (f : A → M) :
    ∑ j ∈ Finset.range (deg src (src a)), f (next^[j + 1] a) =
      ∑ b ∈ outDarts src (src a), f b := by
  have ha' : src (next a) = src a := hsrc a
  have ⟨_, hmaps, hinj, hsurj⟩ := next_orbit_bij src next hsrc hcyc (next a)
  rw [ha'] at hmaps hinj hsurj
  refine Finset.sum_bij (fun j _ => next^[j + 1] a) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Function.iterate_succ_apply]
    exact hmaps hj
  · intro i hi j hj hij
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hij
    exact hinj hi hj hij
  · intro b hb
    rcases hsurj hb with ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [Function.iterate_succ_apply]⟩
  · intro _ _; rfl

omit [Fintype V] in
lemma sum_cycle_decomp {M : Type*} [AddCommMonoid M]
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a : A) (k q : ℕ) (f : A → M) :
    ∑ j ∈ Finset.range (k + q * deg src (src a)), f (next^[j + 1] a) =
      (∑ j ∈ Finset.range k, f (next^[j + 1] a)) +
        q • (∑ b ∈ outDarts src (src a), f b) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : k + (q + 1) * deg src (src a) =
        (k + q * deg src (src a)) + deg src (src a) := by ring
    rw [hsplit, Finset.sum_range_add, ih, succ_nsmul, add_assoc]
    congr 1
    congr 1
    have hshift : ∀ x, next^[k + q * deg src (src a) + x + 1] a =
        next^[x + 1] (next^[k + q * deg src (src a)] a) := by
      intro x
      have : k + q * deg src (src a) + x + 1 = (x + 1) + (k + q * deg src (src a)) := by ring
      rw [this, Function.iterate_add_apply]
    simp_rw [hshift]
    have hsrc' : src (next^[k + q * deg src (src a)] a) = src a :=
      src_iterate_next src next hsrc _ a
    have h1 := sum_cycle_one src next hsrc hcyc (next^[k + q * deg src (src a)] a) f
    rwa [hsrc'] at h1

def lap (f : V → ℤ) (v : V) : ℤ :=
  ∑ a : A, if src a = v then f v - f (src (rev a)) else 0

omit [Fintype V] in
lemma lap_eq_sum_outDarts (f : V → ℤ) (v : V) :
    lap src rev f v = ∑ a ∈ outDarts src v, (f v - f (src (rev a))) := by
  rw [lap, outDarts, Finset.sum_filter]

omit [Fintype V] in
lemma lap_eq_deg_sub (f : V → ℤ) (v : V) :
    lap src rev f v = (deg src v : ℤ) * f v - ∑ a ∈ outDarts src v, f (src (rev a)) := by
  rw [lap_eq_sum_outDarts, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, deg]

omit [Fintype V] in
lemma lap_add (f g : V → ℤ) : lap src rev (f + g) = lap src rev f + lap src rev g := by
  ext v
  simp only [lap, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

omit [Fintype V] in
lemma lap_sub (f g : V → ℤ) : lap src rev (f - g) = lap src rev f - lap src rev g := by
  ext v
  simp only [lap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

omit [Fintype V] in
lemma lap_smul (c : ℤ) (f : V → ℤ) : lap src rev (c • f) = c • lap src rev f := by
  ext v
  simp only [lap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

omit [Fintype V] in
lemma lap_const (c : ℤ) : lap src rev (fun _ => c) = 0 := by
  ext v; simp [lap]

omit [Fintype V] in
lemma signedCut_eq_lap (s : V → Bool) :
    signedCut src rev s = lap src rev (fun v => mark (s v)) := rfl

lemma sum_lap_eq_zero (f : V → ℤ) :
    ∑ v : V, lap src rev f v = 0 := by
  unfold lap
  rw [Finset.sum_comm]
  have h1 : ∀ a : A, (∑ v : V, if src a = v then f v - f (src (rev a)) else 0) =
      f (src a) - f (src (rev a)) := by
    intro a; simp
  simp_rw [h1, Finset.sum_sub_distrib]
  have h2 : ∑ a : A, f (src (rev a)) = ∑ a : A, f (src a) :=
    Equiv.sum_comp rev (fun a => f (src a))
  rw [h2, sub_self]

lemma two_mul_sum_mul_lap (hrev : ∀ a, rev (rev a) = a) (f : V → ℤ) :
    2 * ∑ v : V, f v * lap src rev f v = ∑ a : A, (f (src a) - f (src (rev a))) ^ 2 := by
  have h1 : ∑ v : V, f v * lap src rev f v =
      ∑ a : A, f (src a) * (f (src a) - f (src (rev a))) := by
    simp only [lap, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have h2 : ∑ a : A, f (src a) * (f (src a) - f (src (rev a))) =
      ∑ a : A, f (src (rev a)) * (f (src (rev a)) - f (src a)) := by
    refine Fintype.sum_equiv rev _ _ fun a => ?_
    rw [hrev]
  rw [h1, two_mul]
  conv_lhs => arg 2; rw [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma lap_eq_zero_iff_const (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v) (f : V → ℤ) :
    lap src rev f = 0 ↔ ∀ v, f v = f root := by
  constructor
  · intro hlap
    have hsum : ∑ a : A, (f (src a) - f (src (rev a))) ^ 2 = 0 := by
      rw [← two_mul_sum_mul_lap src rev hrev f, hlap]
      simp
    have hedge : ∀ a : A, f (src a) = f (src (rev a)) := by
      intro a
      have hsq : (f (src a) - f (src (rev a))) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hsum a (Finset.mem_univ a)
      linarith [sq_eq_zero_iff.mp hsq]
    intro v
    have hc := hconn v
    induction hc with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨a, ha1, ha2⟩
      rw [← ha2, ← hedge a, ha1, ih]
  · intro hconst
    have : f = fun _ => f root := funext hconst
    rw [this, lap_const]

inductive ReachLen : ℕ → V → V → Prop
  | zero (u : V) : ReachLen 0 u u
  | succ {k : ℕ} {u v w : V} : ReachLen k u v → Adj src rev v w → ReachLen (k + 1) u w

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma reachLen_of_reflTransGen {u w : V} (h : Relation.ReflTransGen (Adj src rev) u w) :
    ∃ k, ReachLen src rev k u w := by
  induction h with
  | refl => exact ⟨0, ReachLen.zero u⟩
  | tail _ hstep ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, ReachLen.succ hk hstep⟩

lemma exists_superharmonic (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v) :
    ∃ n : V → ℕ, n root = 0 ∧ ∀ v, v ≠ root → 1 ≤ lap src rev (fun w => (n w : ℤ)) v := by
  classical
  have hreach : ∀ v, ∃ k, ReachLen src rev k root v :=
    fun v => reachLen_of_reflTransGen src rev (hconn v)
  let dist : V → ℕ := fun v => Nat.find (hreach v)
  have hdist_spec : ∀ v, ReachLen src rev (dist v) root v := fun v => Nat.find_spec (hreach v)
  have hdist_min : ∀ v k, ReachLen src rev k root v → dist v ≤ k :=
    fun v k hk => Nat.find_min' (hreach v) hk
  have hdist_root : dist root = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min root 0 (ReachLen.zero root))
  have hdist_edge : ∀ a : A, dist (src (rev a)) ≤ dist (src a) + 1 := by
    intro a
    exact hdist_min (src (rev a)) (dist (src a) + 1)
      (ReachLen.succ (hdist_spec (src a)) ⟨a, rfl, rfl⟩)
  have hdist_pred : ∀ v, v ≠ root → ∃ a ∈ outDarts src v, dist (src (rev a)) + 1 = dist v := by
    intro v hv
    have hr := hdist_spec v
    cases h : dist v with
    | zero =>
      rw [h] at hr
      cases hr
      exact (hv rfl).elim
    | succ k =>
      rw [h] at hr
      cases hr with
      | @succ _ _ u _ hru hstep =>
        rcases hstep with ⟨a, ha1, ha2⟩
        refine ⟨rev a, (mem_outDarts src).mpr ha2, ?_⟩
        rw [hrev, ha1]
        have hle1 : dist u ≤ k := hdist_min u k hru
        have hle2 : k + 1 ≤ dist u + 1 := by
          rw [← h]
          exact hdist_min v (dist u + 1) (ReachLen.succ (hdist_spec u) ⟨a, ha1, ha2⟩)
        omega
  let D : ℕ := Finset.univ.sup dist
  let B : ℕ := Finset.univ.sup (deg src) + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hdist_le_D : ∀ v, dist v ≤ D := fun v => Finset.le_sup (f := dist) (Finset.mem_univ v)
  have hdeg_lt_B : ∀ v, deg src v < B := fun v =>
    Nat.lt_succ_of_le (Finset.le_sup (f := deg src) (Finset.mem_univ v))
  let stepSz : ℕ → ℕ := fun r => B ^ (D - r)
  let n : V → ℕ := fun v => ∑ i ∈ Finset.range (dist v), stepSz (i + 1)
  refine ⟨n, ?_, ?_⟩
  · simp [n, hdist_root]
  · intro v hv
    rcases hdist_pred v hv with ⟨a₀, ha₀_mem, ha₀_dist⟩
    have hdv_le : dist v ≤ D := hdist_le_D v
    rw [lap_eq_sum_outDarts, ← Finset.add_sum_erase _ _ ha₀_mem]
    have ha₀_val : (n v : ℤ) - (n (src (rev a₀)) : ℤ) = (stepSz (dist v) : ℤ) := by
      have hrange : dist v = dist (src (rev a₀)) + 1 := ha₀_dist.symm
      dsimp only [n]
      rw [hrange, Finset.sum_range_succ]
      push_cast
      ring
    have hrest : ∀ a ∈ (outDarts src v).erase a₀,
        -(if dist v < D then (stepSz (dist v + 1) : ℤ) else 0) ≤
          (n v : ℤ) - (n (src (rev a)) : ℤ) := by
      intro a ha
      have ha_src : src a = v := (mem_outDarts src).mp (Finset.mem_of_mem_erase ha)
      have hle : dist (src (rev a)) ≤ dist v + 1 := by
        simpa [ha_src] using hdist_edge a
      by_cases hlt : dist (src (rev a)) ≤ dist v
      · have hmono : n (src (rev a)) ≤ n v :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
        have hnonneg : (0 : ℤ) ≤ (n v : ℤ) - (n (src (rev a)) : ℤ) := by omega
        split_ifs <;> linarith [Int.natCast_nonneg (stepSz (dist v + 1))]
      · have heq : dist (src (rev a)) = dist v + 1 := by omega
        have hltD : dist v < D := by
          have := hdist_le_D (src (rev a))
          omega
        rw [if_pos hltD]
        dsimp only [n]
        rw [heq, Finset.sum_range_succ]
        push_cast
        linarith
    have hsum_rest := Finset.sum_le_sum hrest
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_rest
    rw [ha₀_val]
    have hcard_erase : ((outDarts src v).erase a₀).card ≤ B - 1 := by
      have h1 : ((outDarts src v).erase a₀).card + 1 = deg src v := by
        rw [Finset.card_erase_add_one ha₀_mem, deg]
      have h2 := hdeg_lt_B v
      omega
    by_cases hltD : dist v < D
    · rw [if_pos hltD] at hsum_rest
      have hpow : stepSz (dist v) = B * stepSz (dist v + 1) := by
        dsimp only [stepSz]
        have hexp : D - dist v = (D - (dist v + 1)) + 1 := by omega
        rw [hexp, pow_succ']
      have hpos : (1 : ℤ) ≤ (stepSz (dist v + 1) : ℤ) := by
        exact_mod_cast Nat.one_le_pow (D - (dist v + 1)) B hB
      have hmul : (((outDarts src v).erase a₀).card : ℤ) * (stepSz (dist v + 1) : ℤ) ≤
          ((B - 1 : ℕ) : ℤ) * (stepSz (dist v + 1) : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard_erase) (Int.natCast_nonneg _)
      have hsub : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
      have hpow_z : (stepSz (dist v) : ℤ) = (B : ℤ) * (stepSz (dist v + 1) : ℤ) := by
        exact_mod_cast hpow
      rw [hsub, sub_mul, one_mul] at hmul
      rw [mul_neg] at hsum_rest
      linarith
    · rw [if_neg hltD] at hsum_rest
      have hpos : (1 : ℤ) ≤ (stepSz (dist v) : ℤ) := by
        exact_mod_cast Nat.one_le_pow (D - dist v) B hB
      linarith

/-! ### 2. Multi-chip rotor-routing, conservation, termination, and confluence -/

def IsConfig (ρ : V → Option A) : Prop :=
  ρ root = none ∧ ∀ v, v ≠ root → ∃ a, ρ v = some a ∧ src a = v

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma isConfig_of_tree (t : Trees root src rev) : IsConfig root src t.val :=
  ⟨t.property.1, t.property.2.1⟩

omit [Fintype V] [Fintype A] in
lemma isConfig_update {ρ : V → Option A} (hρ : IsConfig root src ρ)
    {w : V} (hw : w ≠ root) {a : A} (ha : src a = w) :
    IsConfig root src (Function.update ρ w (some a)) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm hw), hρ.1], fun v hv => ?_⟩
  by_cases hvw : v = w
  · subst hvw; exact ⟨a, by simp, ha⟩
  · rw [Function.update_of_ne hvw]; exact hρ.2 v hv

def FireStep (w : V) (s₁ s₂ : (V → ℕ) × (V → Option A)) : Prop :=
  w ≠ root ∧ 0 < s₁.1 w ∧
  ∃ a : A, s₁.2 w = some a ∧
    s₂.1 = (fun u => (if u = w then s₁.1 u - 1 else s₁.1 u) +
                     (if u = src (rev (next a)) then 1 else 0)) ∧
    s₂.2 = Function.update s₁.2 w (some (next a))

omit [Fintype V] [Fintype A] in
lemma fireStep_isConfig (hsrc : ∀ a, src (next a) = src a)
    {w : V} {s₁ s₂ : (V → ℕ) × (V → Option A)}
    (hρ : IsConfig root src s₁.2) (hf : FireStep root src rev next w s₁ s₂) :
    IsConfig root src s₂.2 := by
  rcases hf with ⟨hw, _, a, ha, _, hρ2⟩
  rcases hρ.2 w hw with ⟨a', ha', hsrc'⟩
  rw [ha] at ha'
  have hsrca : src a = w := by cases ha'; exact hsrc'
  rw [hρ2]
  exact isConfig_update root src hρ hw (by rw [hsrc, hsrca])

omit [Fintype V] [Fintype A] in
lemma fireStep_deterministic {w : V} {s s₁ s₂ : (V → ℕ) × (V → Option A)}
    (h₁ : FireStep root src rev next w s s₁) (h₂ : FireStep root src rev next w s s₂) :
    s₁ = s₂ := by
  rcases h₁ with ⟨_, _, a₁, ha₁, hc₁, hρ₁⟩
  rcases h₂ with ⟨_, _, a₂, ha₂, hc₂, hρ₂⟩
  rw [ha₁] at ha₂
  cases ha₂
  exact Prod.ext (hc₁.trans hc₂.symm) (hρ₁.trans hρ₂.symm)

omit [Fintype V] [Fintype A] in
lemma fireStep_diamond {w₁ w₂ : V} {s s₁ s₂ : (V → ℕ) × (V → Option A)}
    (hne : w₁ ≠ w₂)
    (h₁ : FireStep root src rev next w₁ s s₁) (h₂ : FireStep root src rev next w₂ s s₂) :
    ∃ s₃, FireStep root src rev next w₂ s₁ s₃ ∧ FireStep root src rev next w₁ s₂ s₃ := by
  rcases h₁ with ⟨hw₁, hc₁_pos, a₁, ha₁, hc₁, hρ₁⟩
  rcases h₂ with ⟨hw₂, hc₂_pos, a₂, ha₂, hc₂, hρ₂⟩
  let b₁ := next a₁
  let b₂ := next a₂
  let t₁ := src (rev b₁)
  let t₂ := src (rev b₂)
  let c₃ : V → ℕ := fun u =>
    (if u = w₂ then s₁.1 u - 1 else s₁.1 u) + (if u = t₂ then 1 else 0)
  let ρ₃ : V → Option A := Function.update s₁.2 w₂ (some b₂)
  refine ⟨(c₃, ρ₃), ?_, ?_⟩
  · refine ⟨hw₂, ?_, a₂, ?_, rfl, rfl⟩
    · rw [hc₁]; dsimp only; rw [if_neg (Ne.symm hne)]; omega
    · rw [hρ₁, Function.update_of_ne (Ne.symm hne), ha₂]
  · refine ⟨hw₁, ?_, a₁, ?_, ?_, ?_⟩
    · rw [hc₂]; dsimp only; rw [if_neg hne]; omega
    · rw [hρ₂, Function.update_of_ne hne, ha₁]
    · ext u
      dsimp only [c₃]
      rw [hc₁, hc₂]
      dsimp only [t₁, t₂, b₁, b₂]
      by_cases hu1 : u = w₁
      · subst hu1
        simp only [ite_true, if_neg hne]
        split_ifs <;> omega
      · by_cases hu2 : u = w₂
        · subst hu2
          simp only [if_neg hu1, ite_true]
          split_ifs <;> omega
        · simp only [if_neg hu1, if_neg hu2]
          split_ifs <;> omega
    · dsimp only [ρ₃]
      rw [hρ₁, hρ₂, Function.update_comm hne]

omit [Fintype V] [Fintype A] in
lemma fireStep_add_chips {w : V} {c₁ c₁' c₂ : V → ℕ} {ρ₁ ρ₂ : V → Option A}
    (hf : FireStep root src rev next w (c₁, ρ₁) (c₁', ρ₂)) :
    FireStep root src rev next w (c₁ + c₂, ρ₁) (c₁' + c₂, ρ₂) := by
  rcases hf with ⟨hw, hpos, a, ha, hc, hρ⟩
  dsimp only at hpos ha hc hρ
  refine ⟨hw, by dsimp only [Pi.add_apply]; omega, a, ha, ?_, hρ⟩
  ext u
  dsimp only [Pi.add_apply]
  rw [hc]
  dsimp only
  by_cases hu : u = w
  · subst hu; simp only [ite_true]; omega
  · simp only [if_neg hu]; omega

inductive FireSeq : List V → (V → ℕ) × (V → Option A) → (V → ℕ) × (V → Option A) → Prop
  | nil (s : (V → ℕ) × (V → Option A)) : FireSeq [] s s
  | cons {w : V} {ws : List V} {s₁ s₂ s₃ : (V → ℕ) × (V → Option A)} :
      FireStep root src rev next w s₁ s₂ → FireSeq ws s₂ s₃ → FireSeq (w :: ws) s₁ s₃

omit [Fintype V] [Fintype A] in
lemma fireSeq_append {ws₁ ws₂ : List V} {s₁ s₂ s₃ : (V → ℕ) × (V → Option A)}
    (h₁ : FireSeq root src rev next ws₁ s₁ s₂) (h₂ : FireSeq root src rev next ws₂ s₂ s₃) :
    FireSeq root src rev next (ws₁ ++ ws₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact FireSeq.cons hstep (ih h₂)

omit [Fintype V] [Fintype A] in
lemma fireSeq_isConfig (hsrc : ∀ a, src (next a) = src a)
    {ws : List V} {s₁ s₂ : (V → ℕ) × (V → Option A)}
    (hρ : IsConfig root src s₁.2) (hseq : FireSeq root src rev next ws s₁ s₂) :
    IsConfig root src s₂.2 := by
  induction hseq with
  | nil _ => exact hρ
  | cons hstep _ ih => exact ih (fireStep_isConfig root src rev next hsrc hρ hstep)

omit [Fintype V] [Fintype A] in
lemma fireSeq_add_chips {ws : List V} {c₁ c₁' c₂ : V → ℕ} {ρ₁ ρ₂ : V → Option A}
    (hseq : FireSeq root src rev next ws (c₁, ρ₁) (c₁', ρ₂)) :
    FireSeq root src rev next ws (c₁ + c₂, ρ₁) (c₁' + c₂, ρ₂) := by
  generalize hs₁ : (c₁, ρ₁) = s₁ at hseq
  generalize hs₂ : (c₁', ρ₂) = s₂ at hseq
  induction hseq generalizing c₁ ρ₁ with
  | nil _ =>
    rw [← hs₁] at hs₂
    cases hs₂
    exact FireSeq.nil _
  | @cons w ws s_a s_b s_c hstep _ ih =>
    subst hs₁
    rcases s_b with ⟨cb, ρb⟩
    exact FireSeq.cons (fireStep_add_chips root src rev next hstep) (ih rfl hs₂)

def IsTerminal (c : V → ℕ) : Prop :=
  ∀ v, v ≠ root → c v = 0

omit [Fintype V] [Fintype A] in
lemma no_fireStep_of_terminal {w : V} {s₁ s₂ : (V → ℕ) × (V → Option A)}
    (ht : IsTerminal root s₁.1) (hf : FireStep root src rev next w s₁ s₂) : False := by
  rcases hf with ⟨hw, hpos, _⟩
  exact absurd (ht w hw) (Nat.ne_of_gt hpos)

omit [Fintype V] [Fintype A] in
lemma fireSeq_strip : ∀ n {ws : List V} {w : V} {s s₁ s_fin : (V → ℕ) × (V → Option A)},
    ws.length = n →
    FireSeq root src rev next ws s s_fin → IsTerminal root s_fin.1 →
    FireStep root src rev next w s s₁ →
    ∃ ws', ws'.length + 1 = n ∧ FireSeq root src rev next ws' s₁ s_fin := by
  intro n
  induction n with
  | zero =>
    intro ws w s s₁ s_fin hlen hseq hterm hstep
    cases ws with
    | nil =>
      cases hseq
      exact (no_fireStep_of_terminal root src rev next hterm hstep).elim
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ws w s s₁ s_fin hlen hseq hterm hstep
    cases ws with
    | nil => simp at hlen
    | cons w₀ ws₀ =>
      cases hseq with
      | cons hstep₀ hseq₀ =>
        have hlen₀ : ws₀.length = n := by simpa using hlen
        by_cases heq : w = w₀
        · subst heq
          have hs : s₁ = _ := fireStep_deterministic root src rev next hstep hstep₀
          rw [hs]
          exact ⟨ws₀, by omega, hseq₀⟩
        · rcases fireStep_diamond root src rev next heq hstep hstep₀ with ⟨s₂, h12, h02⟩
          rcases ih hlen₀ hseq₀ hterm h02 with ⟨ws', hlen', hseq'⟩
          exact ⟨w₀ :: ws', by simp [hlen'], FireSeq.cons h12 hseq'⟩

omit [Fintype V] [Fintype A] in
lemma fireSeq_confluence {ws₁ ws₂ : List V} {s s₁ s₂ : (V → ℕ) × (V → Option A)}
    (h₁ : FireSeq root src rev next ws₁ s s₁) (ht₁ : IsTerminal root s₁.1)
    (h₂ : FireSeq root src rev next ws₂ s s₂) (ht₂ : IsTerminal root s₂.1) :
    s₁ = s₂ := by
  induction h₁ generalizing ws₂ with
  | nil _ =>
    cases h₂ with
    | nil _ => rfl
    | cons hstep _ => exact (no_fireStep_of_terminal root src rev next ht₁ hstep).elim
  | @cons w ws s₀ s_mid _ hstep _ ih =>
    rcases fireSeq_strip root src rev next ws₂.length rfl h₂ ht₂ hstep with ⟨ws', _, hseq'⟩
    exact ih ht₁ hseq'

def inChips (ρ : V → Option A) (f : V → ℕ) (v : V) : ℕ :=
  ∑ w : V, match ρ w with
    | none => 0
    | some a => ∑ j ∈ Finset.range (f w), if src (rev (next^[j + 1] a)) = v then 1 else 0

omit [Fintype A] in
lemma fireSeq_conservation_raw {ws : List V} {s₁ s₂ : (V → ℕ) × (V → Option A)}
    (hseq : FireSeq root src rev next ws s₁ s₂) :
    (ws.count root = 0) ∧
    (∀ v, s₂.2 v = (s₁.2 v).map (fun a => next^[ws.count v] a)) ∧
    (∀ v, s₂.1 v + ws.count v = s₁.1 v + inChips src rev next s₁.2 (fun w => ws.count w) v) := by
  induction hseq with
  | nil s =>
    refine ⟨by simp, fun v => ?_, fun v => ?_⟩
    · cases s.2 v <;> simp
    · simp only [List.count_nil, add_zero, inChips, Finset.range_zero, Finset.sum_empty]
      have : ∀ w : V, (match s.2 w with | none => 0 | some _ => 0) = 0 := fun w => by
        cases s.2 w <;> rfl
      simp [this]
  | @cons w₀ ws₀ s₀ s_mid s_end hstep _ ih =>
    rcases hstep with ⟨hw₀, hc₀_pos, a₀, ha₀, hc_mid, hρ_mid⟩
    rcases ih with ⟨hroot₀, hrot₀, hcons₀⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.count_cons_of_ne hw₀, hroot₀]
    · intro v
      rw [hrot₀ v, hρ_mid]
      by_cases hv : v = w₀
      · subst hv
        rw [Function.update_self, ha₀, List.count_cons_self]
        simp only [Option.map_some]
        rw [Function.iterate_succ_apply]
      · rw [Function.update_of_ne hv, List.count_cons_of_ne (Ne.symm hv)]
    · intro v
      have hcv := hcons₀ v
      rw [hc_mid, hρ_mid] at hcv
      dsimp only at hcv
      have hin_diff :
          inChips src rev next s₀.2 (fun w => (w₀ :: ws₀).count w) v =
          inChips src rev next (Function.update s₀.2 w₀ (some (next a₀)))
            (fun w => ws₀.count w) v +
          (if src (rev (next a₀)) = v then 1 else 0) := by
        unfold inChips
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
        have hother : ∑ w ∈ Finset.univ.erase w₀,
            (match s₀.2 w with
              | none => 0
              | some a => ∑ j ∈ Finset.range ((w₀ :: ws₀).count w),
                  if src (rev (next^[j + 1] a)) = v then 1 else 0) =
            ∑ w ∈ Finset.univ.erase w₀,
            (match Function.update s₀.2 w₀ (some (next a₀)) w with
              | none => 0
              | some a => ∑ j ∈ Finset.range (ws₀.count w),
                  if src (rev (next^[j + 1] a)) = v then 1 else 0) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
          rw [Function.update_of_ne hne, List.count_cons_of_ne (Ne.symm hne)]
        rw [hother, ha₀, Function.update_self]
        dsimp only
        rw [List.count_cons_self]
        have hrange : (∑ j ∈ Finset.range (ws₀.count w₀ + 1),
            if src (rev (next^[j + 1] a₀)) = v then 1 else 0) =
          (if src (rev (next a₀)) = v then 1 else 0) +
          ∑ j ∈ Finset.range (ws₀.count w₀),
            if src (rev (next^[j + 1] (next a₀))) = v then 1 else 0 := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_add, Function.iterate_one, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have : next^[1 + (j + 1)] a₀ = next^[j + 1] (next a₀) := by
            rw [add_comm, Function.iterate_succ_apply]
          rw [this]
        rw [hrange]
        ring
      rw [hin_diff]
      simp only [eq_comm (a := v) (b := src (rev (next a₀)))] at hcv
      by_cases hv : v = w₀
      · subst hv
        rw [if_pos rfl] at hcv
        rw [List.count_cons_self]
        omega
      · rw [if_neg hv] at hcv
        rw [List.count_cons_of_ne (Ne.symm hv)]
        omega

omit [Fintype A] in
lemma fireSeq_conservation {ws : List V} {c₁ c₂ : V → ℕ} {ρ₁ ρ₂ : V → Option A}
    (hseq : FireSeq root src rev next ws (c₁, ρ₁) (c₂, ρ₂)) :
    (ws.count root = 0) ∧
    (∀ v, ρ₂ v = (ρ₁ v).map (fun a => next^[ws.count v] a)) ∧
    (∀ v, c₂ v + ws.count v = c₁ v + inChips src rev next ρ₁ (fun w => ws.count w) v) :=
  fireSeq_conservation_raw root src rev next hseq

omit [Fintype A] in
lemma list_length_eq_sum_count (ws : List V) : ws.length = ∑ w : V, ws.count w := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, ih]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hrest : ∑ w ∈ Finset.univ.erase x, (x :: xs).count w =
        ∑ w ∈ Finset.univ.erase x, xs.count w :=
      Finset.sum_congr rfl fun w hw => List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hw))
    rw [hrest, List.count_cons_self]
    omega

lemma fireSeq_length_bound (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (c : V → ℕ) :
    ∃ M : ℕ, ∀ (ρ : V → Option A), IsConfig root src ρ →
      ∀ (ws : List V) (s₂ : (V → ℕ) × (V → Option A)),
        FireSeq root src rev next ws (c, ρ) s₂ → ws.length ≤ M := by
  rcases exists_superharmonic root src rev hrev hconn with ⟨n, hn_root, hn_lap⟩
  let maxN : ℕ := Finset.univ.sup n
  let maxD : ℕ := Finset.univ.sup (deg src)
  let sumA : ℕ := ∑ w : V, deg src w
  let B : ℕ := (∑ v : V, c v * n v) + sumA * maxN
  refine ⟨maxD * B + sumA, fun ρ hρ ws s₂ hseq => ?_⟩
  rcases s₂ with ⟨c₂, ρ₂⟩
  rcases fireSeq_conservation root src rev next hseq with ⟨hroot, _, hcons⟩
  let f : V → ℕ := fun w => ws.count w
  let q : V → ℕ := fun w => if w = root then 0 else f w / deg src w
  let r : V → ℕ := fun w => if w = root then 0 else f w % deg src w
  have hf_decomp : ∀ w, f w = r w + q w * deg src w := by
    intro w
    by_cases hw : w = root
    · subst hw; simp [f, q, r, hroot]
    · simp only [q, r, if_neg hw]
      have := (Nat.div_add_mod (f w) (deg src w)).symm
      linarith [mul_comm (deg src w) (f w / deg src w)]
  have hr_le : ∀ w, r w ≤ deg src w := by
    intro w
    by_cases hw : w = root
    · simp [r, hw]
    · simp only [r, if_neg hw]
      exact le_of_lt (Nat.mod_lt _ (deg_pos root src rev hconn hw))
  have hpot : ((∑ w : V, q w : ℕ) : ℤ) ≤ (B : ℤ) := by
    have hsum_cons :
        ∑ v : V, (c₂ v : ℤ) * (n v : ℤ) + ∑ v : V, (f v : ℤ) * (n v : ℤ) =
        ∑ v : V, (c v : ℤ) * (n v : ℤ) +
          ∑ v : V, (inChips src rev next ρ f v : ℤ) * (n v : ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : (c₂ v : ℤ) + (f v : ℤ) = (c v : ℤ) + (inChips src rev next ρ f v : ℤ) := by
        exact_mod_cast hcons v
      rw [← add_mul, ← add_mul, hv]
    have hin_swap :
        ∑ v : V, (inChips src rev next ρ f v : ℤ) * (n v : ℤ) =
        ∑ w : V, match ρ w with
          | none => (0 : ℤ)
          | some a => ∑ j ∈ Finset.range (f w), (n (src (rev (next^[j + 1] a))) : ℤ) := by
      unfold inChips
      simp only [Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases ρ w with
      | none => simp
      | some a =>
        simp only [Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hterm : ∑ v : V,
            ((if src (rev (next^[j + 1] a)) = v then 1 else 0 : ℕ) : ℤ) * (n v : ℤ) =
            ∑ v : V, if src (rev (next^[j + 1] a)) = v then (n v : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp
        rw [hterm, Finset.sum_ite_eq]
        simp
    have hterm_le : ∀ w : V,
        (match ρ w with
          | none => (0 : ℤ)
          | some a => ∑ j ∈ Finset.range (f w), (n (src (rev (next^[j + 1] a))) : ℤ)) -
        (f w : ℤ) * (n w : ℤ) ≤
        ((r w * maxN : ℕ) : ℤ) - (q w : ℤ) := by
      intro w
      by_cases hw : w = root
      · subst hw
        rw [hρ.1]
        simp [f, q, r, hroot]
      · rcases hρ.2 w hw with ⟨a, ha, hsrca⟩
        rw [ha]
        dsimp only
        have hdecomp_w : f w = r w + q w * deg src (src a) := by
          rw [hsrca]; exact hf_decomp w
        rw [hdecomp_w]
        rw [sum_cycle_decomp src next hsrc hcyc a (r w) (q w)
          (fun b => (n (src (rev b)) : ℤ))]
        rw [hsrca, nsmul_eq_mul]
        have hrem_le : ∑ j ∈ Finset.range (r w), (n (src (rev (next^[j + 1] a))) : ℤ) ≤
            ((r w * maxN : ℕ) : ℤ) := by
          calc ∑ j ∈ Finset.range (r w), (n (src (rev (next^[j + 1] a))) : ℤ)
              ≤ ∑ _j ∈ Finset.range (r w), (maxN : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ _)
            _ = ((r w * maxN : ℕ) : ℤ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast; ring
        have hlap_w : 1 ≤ (deg src w : ℤ) * (n w : ℤ) -
            ∑ b ∈ outDarts src w, (n (src (rev b)) : ℤ) := by
          have := hn_lap w hw
          rwa [lap_eq_deg_sub] at this
        have hq_nonneg : (0 : ℤ) ≤ (q w : ℤ) := Int.natCast_nonneg _
        have hq_mul : (q w : ℤ) ≤ (q w : ℤ) * ((deg src w : ℤ) * (n w : ℤ) -
            ∑ b ∈ outDarts src w, (n (src (rev b)) : ℤ)) := by
          nlinarith
        have hr_nonneg : (0 : ℤ) ≤ (r w : ℤ) * (n w : ℤ) := by positivity
        push_cast at hrem_le ⊢
        rw [mul_sub, ← mul_assoc] at hq_mul
        rw [add_mul]
        linarith
    have hsum_ineq := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hterm_le w)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hin_swap] at hsum_ineq
    have hs2_nonneg : (0 : ℤ) ≤ ∑ v : V, (c₂ v : ℤ) * (n v : ℤ) :=
      Finset.sum_nonneg fun v _ => by positivity
    have hrmax : ∑ w : V, ((r w * maxN : ℕ) : ℤ) ≤ ((sumA * maxN : ℕ) : ℤ) := by
      have hnat : ∑ w : V, r w * maxN ≤ sumA * maxN := by
        dsimp only [sumA]
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right maxN (Finset.sum_le_sum fun w _ => hr_le w)
      exact_mod_cast hnat
    have hc_eq : ∑ v : V, (c v : ℤ) * (n v : ℤ) = ((∑ v : V, c v * n v : ℕ) : ℤ) := by
      push_cast; rfl
    have hq_eq : ∑ w : V, (q w : ℤ) = ((∑ w : V, q w : ℕ) : ℤ) := by
      push_cast; rfl
    have hB_eq : (B : ℤ) = ((∑ v : V, c v * n v : ℕ) : ℤ) + ((sumA * maxN : ℕ) : ℤ) := by
      dsimp only [B]; push_cast; rfl
    linarith
  have hq_nat : ∑ w : V, q w ≤ B := by exact_mod_cast hpot
  rw [list_length_eq_sum_count ws]
  calc ∑ w : V, f w
      = ∑ w : V, (r w + q w * deg src w) := Finset.sum_congr rfl fun w _ => hf_decomp w
    _ = (∑ w : V, r w) + ∑ w : V, q w * deg src w := Finset.sum_add_distrib
    _ ≤ sumA + ∑ w : V, q w * maxD := by
        refine Nat.add_le_add (Finset.sum_le_sum fun w _ => hr_le w) ?_
        exact Finset.sum_le_sum fun w _ =>
          Nat.mul_le_mul_left (q w) (Finset.le_sup (f := deg src) (Finset.mem_univ w))
    _ = sumA + (∑ w : V, q w) * maxD := by rw [← Finset.sum_mul]
    _ ≤ sumA + B * maxD := Nat.add_le_add_left (Nat.mul_le_mul_right maxD hq_nat) sumA
    _ = maxD * B + sumA := by ring

/-! ### 3. Single-chip routing, spanning-tree preservation, and unicycle bijection -/

def unitChip (v : V) : V → ℕ := fun u => if u = v then 1 else 0

omit [Fintype V] [Fintype A] in
lemma step_to_fireStep {ρ : V → Option A} (hρ : IsConfig root src ρ) {v : V} (hv : v ≠ root) :
    FireStep root src rev next v (unitChip v, ρ)
      (unitChip (step root src rev next (v, ρ)).1, (step root src rev next (v, ρ)).2) := by
  rcases hρ.2 v hv with ⟨a, ha, _⟩
  refine ⟨hv, by simp [unitChip], a, ha, ?_, ?_⟩
  · ext u
    dsimp only
    simp only [step, if_neg hv, ha, unitChip]
    split_ifs <;> omega
  · simp [step, if_neg hv, ha]

omit [Fintype V] [Fintype A] in
lemma step_iterate_to_fireSeq (hsrc : ∀ a, src (next a) = src a) :
    ∀ n (v : V) (ρ : V → Option A), IsConfig root src ρ →
      ∃ ws, FireSeq root src rev next ws (unitChip v, ρ)
        (unitChip ((step root src rev next)^[n] (v, ρ)).1,
          ((step root src rev next)^[n] (v, ρ)).2)
  | 0, v, ρ, _ => ⟨[], FireSeq.nil _⟩
  | n + 1, v, ρ, hρ => by
    rw [Function.iterate_succ_apply]
    by_cases hv : v = root
    · rw [hv]
      have hfix : step root src rev next (root, ρ) = (root, ρ) := by simp [step]
      rw [hfix]
      exact step_iterate_to_fireSeq hsrc n root ρ hρ
    · have hst := step_to_fireStep root src rev next hρ hv
      have hρ' := fireStep_isConfig root src rev next hsrc hρ hst
      rcases step_iterate_to_fireSeq hsrc n _ _ hρ' with ⟨ws, hseq⟩
      exact ⟨v :: ws, FireSeq.cons hst hseq⟩

def ReachesRootOr (u : V) (ρ : V → Option A) : Prop :=
  ∀ x : V, ∃ k : ℕ, (parent root src rev ρ)^[k] x = root ∨ (parent root src rev ρ)^[k] x = u

omit [Fintype V] [Fintype A] in
lemma reachesRootOr_step {ρ : V → Option A} (hρ : IsConfig root src ρ) {u : V} (hu : u ≠ root)
    (hinv : ReachesRootOr root src rev u ρ) :
    ReachesRootOr root src rev (step root src rev next (u, ρ)).1
      (step root src rev next (u, ρ)).2 := by
  classical
  rcases hρ.2 u hu with ⟨a, ha, _⟩
  have hstep_eq : step root src rev next (u, ρ) =
      (src (rev (next a)), Function.update ρ u (some (next a))) := by
    simp [step, if_neg hu, ha]
  rw [hstep_eq]
  set ρ' := Function.update ρ u (some (next a))
  set u' := src (rev (next a))
  have hpar_ne : ∀ y, y ≠ u → parent root src rev ρ' y = parent root src rev ρ y := by
    intro y hy
    simp [parent, ρ', Function.update_of_ne hy]
  have hpar_u : parent root src rev ρ' u = u' := by
    simp [parent, ρ', u']
  intro x
  let k := Nat.find (hinv x)
  have hk := Nat.find_spec (hinv x)
  have hmin : ∀ i < k, (parent root src rev ρ)^[i] x ≠ root ∧ (parent root src rev ρ)^[i] x ≠ u := by
    intro i hi
    have hni := Nat.find_min (hinv x) hi
    push Not at hni
    exact hni
  have hagree : ∀ i ≤ k, (parent root src rev ρ')^[i] x = (parent root src rev ρ)^[i] x := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
      exact hpar_ne _ (hmin i hi).2
  rw [← hagree k le_rfl] at hk
  rcases hk with hroot | hu_eq
  · exact ⟨k, Or.inl hroot⟩
  · refine ⟨k + 1, Or.inr ?_⟩
    rw [Function.iterate_succ_apply', hu_eq, hpar_u]

omit [Fintype V] [Fintype A] in
lemma reachesRootOr_iterate (hsrc : ∀ a, src (next a) = src a) :
    ∀ n (u : V) (ρ : V → Option A), IsConfig root src ρ →
      ReachesRootOr root src rev u ρ →
      IsConfig root src ((step root src rev next)^[n] (u, ρ)).2 ∧
      ReachesRootOr root src rev ((step root src rev next)^[n] (u, ρ)).1
        ((step root src rev next)^[n] (u, ρ)).2
  | 0, _, _, hρ, hinv => ⟨hρ, hinv⟩
  | n + 1, u, ρ, hρ, hinv => by
    rw [Function.iterate_succ_apply]
    by_cases hu : u = root
    · rw [hu] at hinv ⊢
      have hfix : step root src rev next (root, ρ) = (root, ρ) := by simp [step]
      rw [hfix]
      exact reachesRootOr_iterate hsrc n root ρ hρ hinv
    · have hst := step_to_fireStep root src rev next hρ hu
      have hρ' := fireStep_isConfig root src rev next hsrc hρ hst
      have hinv' := reachesRootOr_step root src rev next hρ hu hinv
      exact reachesRootOr_iterate hsrc n _ _ hρ' hinv'

lemma step_reaches_root (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (ρ : V → Option A) (hρ : IsConfig root src ρ) :
    ∃ n : ℕ, ((step root src rev next)^[n] (v, ρ)).1 = root := by
  rcases fireSeq_length_bound root src rev next hrev hconn hsrc hcyc (unitChip v) with ⟨M, hM⟩
  by_contra hall
  push Not at hall
  have hfire : ∀ n, ∃ ws, ws.length = n ∧
      FireSeq root src rev next ws (unitChip v, ρ)
        (unitChip ((step root src rev next)^[n] (v, ρ)).1,
          ((step root src rev next)^[n] (v, ρ)).2) := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, FireSeq.nil _⟩
    | succ n ih =>
      rcases ih with ⟨ws, hlen, hseq⟩
      have hne : ((step root src rev next)^[n] (v, ρ)).1 ≠ root := hall n
      have hρn := fireSeq_isConfig root src rev next hsrc hρ hseq
      have hst := step_to_fireStep root src rev next hρn hne
      refine ⟨ws ++ [((step root src rev next)^[n] (v, ρ)).1], by simp [hlen], ?_⟩
      rw [Function.iterate_succ_apply']
      exact fireSeq_append root src rev next hseq (FireSeq.cons hst (FireSeq.nil _))
  rcases hfire (M + 1) with ⟨ws, hlen, hseq⟩
  have hle := hM ρ hρ ws _ hseq
  omega

noncomputable def routeFun (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (t : Trees root src rev) : Trees root src rev :=
  let hex := step_reaches_root root src rev next hrev hconn hsrc hcyc v t.val
    (isConfig_of_tree root src rev t)
  let n := Nat.find hex
  let p := (step root src rev next)^[n] (v, t.val)
  ⟨p.2, by
    have hp1 : p.1 = root := Nat.find_spec hex
    have hinv0 : ReachesRootOr root src rev v t.val :=
      fun x => (t.property.2.2 x).imp fun _ hk => Or.inl hk
    have ⟨hcfg, hinv⟩ := reachesRootOr_iterate root src rev next hsrc n v t.val
      (isConfig_of_tree root src rev t) hinv0
    refine ⟨hcfg.1, hcfg.2, fun x => ?_⟩
    rcases hinv x with ⟨k, hk | hk⟩
    · exact ⟨k, hk⟩
    · exact ⟨k, hk.trans hp1⟩⟩

lemma step_reaches_routeFun (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (t : Trees root src rev) :
    ∃ n : ℕ, (step root src rev next)^[n] (v, t.val) =
      (root, (routeFun root src rev next hrev hconn hsrc hcyc v t).val) := by
  let hex := step_reaches_root root src rev next hrev hconn hsrc hcyc v t.val
    (isConfig_of_tree root src rev t)
  refine ⟨Nat.find hex, ?_⟩
  exact Prod.ext (Nat.find_spec hex) rfl

lemma routeFun_fireSeq (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (t : Trees root src rev) :
    ∃ ws, FireSeq root src rev next ws (unitChip v, t.val)
      (unitChip root, (routeFun root src rev next hrev hconn hsrc hcyc v t).val) := by
  rcases step_reaches_routeFun root src rev next hrev hconn hsrc hcyc v t with ⟨n, hn⟩
  rcases step_iterate_to_fireSeq root src rev next hsrc n v t.val
    (isConfig_of_tree root src rev t) with ⟨ws, hseq⟩
  rw [hn] at hseq
  exact ⟨ws, hseq⟩

lemma routeFun_root (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (t : Trees root src rev) :
    routeFun root src rev next hrev hconn hsrc hcyc root t = t := by
  rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc root t with ⟨ws, hseq⟩
  have hterm : IsTerminal root (unitChip root) := by
    intro w hw; simp [unitChip, hw]
  have heq := fireSeq_confluence root src rev next hseq hterm (FireSeq.nil _) hterm
  exact Subtype.ext (congrArg Prod.snd heq)

/-! ### Unicycle bijection proving injectivity (hence bijectivity) of `routeFun v` -/

def parentV (v : V) (ρ : V → Option A) (x : V) : V :=
  if x = root then v else parent root src rev ρ x

def FuncUnicycle (f : V → V) (u : V) : Prop :=
  (∀ x : V, ∃ k : ℕ, f^[k] x = u) ∧ (∃ k : ℕ, 0 < k ∧ f^[k] u = u)

omit [Fintype V] [Fintype A] [DecidableEq V] in
lemma funcUnicycle_unique_pred {f : V → V} {u : V} (hu : FuncUnicycle f u) :
    ∃! p : V, f p = u ∧ ∃ m : ℕ, f^[m] u = p := by
  classical
  let k := Nat.find hu.2
  have hk_pos : 0 < k := (Nat.find_spec hu.2).1
  have hk_eq : f^[k] u = u := (Nat.find_spec hu.2).2
  have hmod : ∀ n, f^[n] u = f^[n % k] u := by
    intro n
    have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    suffices ∀ q, f^[k * q] u = u by rw [this]
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hk_eq]
  refine ⟨f^[k - 1] u, ⟨?_, k - 1, rfl⟩, ?_⟩
  · rw [← Function.iterate_succ_apply' f (k - 1) u, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos, hk_eq]
  · rintro q ⟨hfq, m, rfl⟩
    rw [hmod m]
    have hlt : m % k < k := Nat.mod_lt m hk_pos
    have hsucc : f^[m % k + 1] u = u := by
      rw [Function.iterate_succ_apply', ← hmod m, hfq]
    have hge : k ≤ m % k + 1 := by
      by_contra hlt'
      push Not at hlt'
      exact Nat.find_min hu.2 hlt' ⟨Nat.succ_pos _, hsucc⟩
    have heq : m % k = k - 1 := by omega
    rw [heq]

omit [Fintype V] [Fintype A] in
lemma funcUnicycle_update {f : V → V} {u : V} (hu : FuncUnicycle f u) (w : V) :
    FuncUnicycle (Function.update f u w) w ∧
    (Function.update f u w) u = w ∧
    ∃ m : ℕ, (Function.update f u w)^[m] w = u := by
  classical
  let f' := Function.update f u w
  have hreach_u : ∀ x : V, ∃ j : ℕ, f'^[j] x = u := by
    intro x
    let j := Nat.find (hu.1 x)
    have hj := Nat.find_spec (hu.1 x)
    have hagree : ∀ i ≤ j, f'^[i] x = f^[i] x := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
        have hne : f^[i] x ≠ u := Nat.find_min (hu.1 x) hi
        exact Function.update_of_ne hne w f
    exact ⟨j, by rw [hagree j le_rfl, hj]⟩
  rcases hreach_u w with ⟨m, hm⟩
  have hfu : f' u = w := Function.update_self u w f
  refine ⟨⟨fun x => ?_, ⟨m + 1, Nat.succ_pos m, ?_⟩⟩, hfu, m, hm⟩
  · rcases hreach_u x with ⟨j, hj⟩
    exact ⟨j + 1, by change f'^[j + 1] x = w; rw [Function.iterate_succ_apply', hj, hfu]⟩
  · change f'^[m + 1] w = w
    rw [Function.iterate_succ_apply', hm, hfu]

abbrev Unicycle (v : V) :=
  {p : V × (V → Option A) // IsConfig root src p.2 ∧ FuncUnicycle (parentV root src rev v p.2) p.1}

omit [Fintype V] [Fintype A] in
lemma tree_is_unicycle {v : V} (t : Trees root src rev) :
    FuncUnicycle (parentV root src rev v t.val) root := by
  classical
  have hpar_eq : ∀ x, x ≠ root → parentV root src rev v t.val x = parent root src rev t.val x :=
    fun x hx => if_neg hx
  have hreach : ∀ x : V, ∃ k, (parentV root src rev v t.val)^[k] x = root := by
    intro x
    let k := Nat.find (t.property.2.2 x)
    have hk := Nat.find_spec (t.property.2.2 x)
    have hagree : ∀ i ≤ k,
        (parentV root src rev v t.val)^[i] x = (parent root src rev t.val)^[i] x := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
        exact hpar_eq _ (Nat.find_min (t.property.2.2 x) hi)
    exact ⟨k, by rw [hagree k le_rfl, hk]⟩
  refine ⟨hreach, ?_⟩
  rcases hreach v with ⟨k, hk⟩
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  rw [Function.iterate_succ_apply]
  have hroot : parentV root src rev v t.val root = v := by simp [parentV]
  rw [hroot, hk]

def unicycleFwd (hsrc : ∀ a, src (next a) = src a) {v : V}
    (x : Unicycle root src rev v) : Unicycle root src rev v :=
  if hu : x.val.1 = root then
    ⟨(v, x.val.2), x.property.1, by
      have hfu := x.property.2
      rw [hu] at hfu
      set g := parentV root src rev v x.val.2
      have hpv : g root = v := by simp [g, parentV]
      refine ⟨fun z => ?_, ?_⟩
      · rcases hfu.1 z with ⟨k, hk⟩
        exact ⟨k + 1, by change g^[k + 1] z = v; rw [Function.iterate_succ_apply', hk, hpv]⟩
      · rcases hfu.2 with ⟨k, hkpos, hkeq⟩
        refine ⟨k, hkpos, ?_⟩
        change g^[k] v = v
        calc g^[k] v = g^[k] (g root) := by rw [hpv]
          _ = g (g^[k] root) := by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
          _ = g root := by rw [hkeq]
          _ = v := hpv⟩
  else
    ⟨step root src rev next x.val, by
      rcases x.property.1.2 x.val.1 hu with ⟨a, ha, hsrca⟩
      have hst : step root src rev next x.val =
          (src (rev (next a)), Function.update x.val.2 x.val.1 (some (next a))) := by
        simp [step, if_neg hu, ha]
      rw [hst]
      refine ⟨isConfig_update root src x.property.1 hu (by rw [hsrc, hsrca]), ?_⟩
      have hpar_upd : parentV root src rev v (Function.update x.val.2 x.val.1 (some (next a))) =
          Function.update (parentV root src rev v x.val.2) x.val.1 (src (rev (next a))) := by
        ext z
        by_cases hzu : z = x.val.1
        · subst hzu
          simp [parentV, if_neg hu, parent]
        · by_cases hzr : z = root
          · subst hzr; simp [parentV, Function.update_of_ne hzu]
          · simp [parentV, if_neg hzr, parent, Function.update_of_ne hzu]
      rw [hpar_upd]
      exact (funcUnicycle_update x.property.2 (src (rev (next a)))).1⟩

noncomputable def unicycleBwd (hsrc : ∀ a, src (next a) = src a) {v : V}
    (y : Unicycle root src rev v) : Unicycle root src rev v :=
  let hpred := funcUnicycle_unique_pred y.property.2
  let p := Classical.choose hpred
  if hp : p = root then
    ⟨(root, y.val.2), y.property.1, by
      have hp_spec : parentV root src rev v y.val.2 p = y.val.1 ∧
          ∃ m, (parentV root src rev v y.val.2)^[m] y.val.1 = p := (Classical.choose_spec hpred).1
      rw [hp] at hp_spec
      rcases hp_spec with ⟨hpy, m, hm⟩
      refine ⟨fun z => ?_, ?_⟩
      · rcases y.property.2.1 z with ⟨k, hk⟩
        exact ⟨k + m, by rw [add_comm, Function.iterate_add_apply, hk, hm]⟩
      · exact ⟨m + 1, Nat.succ_pos m, by rw [Function.iterate_succ_apply, hpy, hm]⟩⟩
  else
    let a := Classical.choose (y.property.1.2 p hp)
    let ρ' := Function.update y.val.2 p (some (next.symm a))
    ⟨(p, ρ'), by
      have ha_spec := Classical.choose_spec (y.property.1.2 p hp)
      have hp_spec : parentV root src rev v y.val.2 p = y.val.1 ∧
          ∃ m, (parentV root src rev v y.val.2)^[m] y.val.1 = p := (Classical.choose_spec hpred).1
      have hsrc_symm : src (next.symm a) = p := by
        have := hsrc (next.symm a)
        rw [Equiv.apply_symm_apply] at this
        rw [← this, ha_spec.2]
      refine ⟨isConfig_update root src y.property.1 hp hsrc_symm, ?_⟩
      have hfu_p : FuncUnicycle (parentV root src rev v y.val.2) p := by
        rcases hp_spec with ⟨hpy, m, hm⟩
        refine ⟨fun z => ?_, ⟨m + 1, Nat.succ_pos m, by rw [Function.iterate_succ_apply, hpy, hm]⟩⟩
        rcases y.property.2.1 z with ⟨k, hk⟩
        exact ⟨k + m, by rw [add_comm, Function.iterate_add_apply, hk, hm]⟩
      have hpar_upd : parentV root src rev v ρ' =
          Function.update (parentV root src rev v y.val.2) p (src (rev (next.symm a))) := by
        ext z
        by_cases hzp : z = p
        · subst hzp; simp [ρ', parentV, if_neg hp, parent]
        · by_cases hzr : z = root
          · subst hzr; simp [parentV, Function.update_of_ne hzp]
          · simp [ρ', parentV, if_neg hzr, parent, Function.update_of_ne hzp]
      rw [hpar_upd]
      have hupd := funcUnicycle_update hfu_p (src (rev (next.symm a)))
      rcases hupd with ⟨hfu_w, hfw, m, hm⟩
      refine ⟨fun z => ?_, ⟨m + 1, Nat.succ_pos m, by rw [Function.iterate_succ_apply, hfw, hm]⟩⟩
      rcases hfu_w.1 z with ⟨k, hk⟩
      exact ⟨k + m, by rw [add_comm, Function.iterate_add_apply, hk, hm]⟩⟩

omit [Fintype V] [Fintype A] in
lemma unicycleBwd_fwd (hsrc : ∀ a, src (next a) = src a) {v : V}
    (x : Unicycle root src rev v) :
    unicycleBwd root src rev next hsrc (unicycleFwd root src rev next hsrc x) = x := by
  apply Subtype.ext
  set y := unicycleFwd root src rev next hsrc x
  set hpred := funcUnicycle_unique_pred y.property.2
  set p := Classical.choose hpred
  have hp_uniq := (Classical.choose_spec hpred).2
  by_cases hu : x.val.1 = root
  · have hy_val : y.val = (v, x.val.2) := by
      dsimp only [y, unicycleFwd]
      rw [dif_pos hu]
    have hp_eq : p = root := by
      have hroot_pred : parentV root src rev v y.val.2 root = y.val.1 ∧
          ∃ m, (parentV root src rev v y.val.2)^[m] y.val.1 = root := by
        rw [hy_val]
        refine ⟨by simp [parentV], ?_⟩
        have hfu := x.property.2
        rw [hu] at hfu
        exact hfu.1 v
      exact (hp_uniq root hroot_pred).symm
    have hbwd : (unicycleBwd root src rev next hsrc y).val = (root, y.val.2) := by
      dsimp only [unicycleBwd]
      have hp_eq' : Classical.choose (funcUnicycle_unique_pred y.property.2) = root := hp_eq
      rw [dif_pos hp_eq']
    rw [hbwd, hy_val]
    exact Prod.ext hu.symm rfl
  · rcases x.property.1.2 x.val.1 hu with ⟨a, ha, _⟩
    have hy_val : y.val = (src (rev (next a)), Function.update x.val.2 x.val.1 (some (next a))) := by
      dsimp only [y, unicycleFwd]
      rw [dif_neg hu]
      simp [step, if_neg hu, ha]
    have hpar_upd : parentV root src rev v y.val.2 =
        Function.update (parentV root src rev v x.val.2) x.val.1 (src (rev (next a))) := by
      rw [hy_val]
      ext z
      by_cases hzu : z = x.val.1
      · subst hzu; simp [parentV, if_neg hu, parent]
      · by_cases hzr : z = root
        · subst hzr; simp [parentV, Function.update_of_ne hzu]
        · simp [parentV, if_neg hzr, parent, Function.update_of_ne hzu]
    have hp_eq : p = x.val.1 := by
      have hupd := funcUnicycle_update x.property.2 (src (rev (next a)))
      have hx_pred : parentV root src rev v y.val.2 x.val.1 = y.val.1 ∧
          ∃ m, (parentV root src rev v y.val.2)^[m] y.val.1 = x.val.1 := by
        rw [hpar_upd, hy_val]
        exact ⟨hupd.2.1, hupd.2.2⟩
      exact (hp_uniq x.val.1 hx_pred).symm
    have hp_ne : p ≠ root := by rw [hp_eq]; exact hu
    have hbwd : (unicycleBwd root src rev next hsrc y).val =
        (p, Function.update y.val.2 p (some (next.symm (Classical.choose (y.property.1.2 p hp_ne))))) := by
      dsimp only [unicycleBwd]
      have hp_ne' : Classical.choose (funcUnicycle_unique_pred y.property.2) ≠ root := hp_ne
      rw [dif_neg hp_ne']
    rw [hbwd]
    have ha_chosen : Classical.choose (y.property.1.2 p hp_ne) = next a := by
      have h1 : y.val.2 p = some (Classical.choose (y.property.1.2 p hp_ne)) :=
        (Classical.choose_spec (y.property.1.2 p hp_ne)).1
      have h2 : y.val.2 p = some (next a) := by
        rw [hy_val, hp_eq]
        exact Function.update_self _ _ _
      exact Option.some.inj (h1.symm.trans h2)
    refine Prod.ext hp_eq ?_
    ext z
    rw [ha_chosen, Equiv.symm_apply_apply, hy_val, hp_eq]
    by_cases hzu : z = x.val.1
    · subst hzu; simp [ha]
    · simp [Function.update_of_ne hzu]

lemma routeFun_injective (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) :
    Function.Injective (routeFun root src rev next hrev hconn hsrc hcyc v) := by
  by_cases hv : v = root
  · subst hv
    intro t₁ t₂ h
    rw [routeFun_root, routeFun_root] at h
    exact h
  · intro t₁ t₂ hroute
    let F := unicycleFwd root src rev next hsrc (v := v)
    have hF_inj : Function.Injective F :=
      Function.LeftInverse.injective (unicycleBwd_fwd root src rev next hsrc (v := v))
    have hiter : ∀ (t : Trees root src rev),
        ∃ m : ℕ, 0 < m ∧
          (∀ j, 0 < j → j < m → (F^[j] ⟨(root, t.val), isConfig_of_tree root src rev t,
            tree_is_unicycle root src rev t⟩).val.1 ≠ root) ∧
          (F^[m] ⟨(root, t.val), isConfig_of_tree root src rev t,
            tree_is_unicycle root src rev t⟩).val =
            (root, (routeFun root src rev next hrev hconn hsrc hcyc v t).val) := by
      intro t
      let hex := step_reaches_root root src rev next hrev hconn hsrc hcyc v t.val
        (isConfig_of_tree root src rev t)
      let n := Nat.find hex
      let x₀ : Unicycle root src rev v :=
        ⟨(root, t.val), isConfig_of_tree root src rev t, tree_is_unicycle root src rev t⟩
      have hstep_agree : ∀ j ≤ n, (F^[j + 1] x₀).val = (step root src rev next)^[j] (v, t.val) := by
        intro j hj
        induction j with
        | zero => simp [F, x₀, unicycleFwd]
        | succ j ih =>
          rw [Function.iterate_succ_apply' F (j + 1) x₀,
              Function.iterate_succ_apply' (step root src rev next) j (v, t.val)]
          have hprev := ih (Nat.le_of_succ_le hj)
          have hne : (F^[j + 1] x₀).val.1 ≠ root := by
            rw [hprev]
            exact Nat.find_min hex hj
          have hfwd : (F (F^[j + 1] x₀)).val = step root src rev next (F^[j + 1] x₀).val := by
            dsimp only [F, unicycleFwd]
            rw [dif_neg hne]
          rw [hfwd, hprev]
      refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
      · intro j hjpos hjlt
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos) with ⟨j', rfl⟩
        rw [hstep_agree j' (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hjlt))]
        exact Nat.find_min hex (Nat.lt_of_succ_lt_succ hjlt)
      · rw [hstep_agree n le_rfl]
        exact Prod.ext (Nat.find_spec hex) rfl
    rcases hiter t₁ with ⟨m₁, hm₁_pos, hm₁_min, hm₁_eq⟩
    rcases hiter t₂ with ⟨m₂, hm₂_pos, hm₂_min, hm₂_eq⟩
    let x₁ : Unicycle root src rev v :=
      ⟨(root, t₁.val), isConfig_of_tree root src rev t₁, tree_is_unicycle root src rev t₁⟩
    let x₂ : Unicycle root src rev v :=
      ⟨(root, t₂.val), isConfig_of_tree root src rev t₂, tree_is_unicycle root src rev t₂⟩
    have hFm : F^[m₁] x₁ = F^[m₂] x₂ := by
      apply Subtype.ext
      rw [hm₁_eq, hm₂_eq, hroute]
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hsub : F^[m₂ - m₁] x₂ = x₁ := by
        apply hF_inj.iterate m₁
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), hFm]
      have hroot_hit : (F^[m₂ - m₁] x₂).val.1 = root := by rw [hsub]
      exact (hm₂_min (m₂ - m₁) (Nat.sub_pos_of_lt hlt) (Nat.sub_lt hm₂_pos hm₁_pos) hroot_hit).elim
    · subst heq
      have hx : x₁ = x₂ := hF_inj.iterate m₁ hFm
      exact Subtype.ext (congrArg (fun x => x.val.2) hx)
    · have hsub : F^[m₁ - m₂] x₁ = x₂ := by
        apply hF_inj.iterate m₂
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt), hFm.symm]
      have hroot_hit : (F^[m₁ - m₂] x₁).val.1 = root := by rw [hsub]
      exact (hm₁_min (m₁ - m₂) (Nat.sub_pos_of_lt hgt) (Nat.sub_lt hm₁_pos hm₂_pos) hroot_hit).elim

noncomputable def routePerm (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) : Equiv.Perm (Trees root src rev) :=
  letI : Finite (Trees root src rev) := Subtype.finite
  Equiv.ofBijective (routeFun root src rev next hrev hconn hsrc hcyc v)
    (Finite.injective_iff_bijective.mp (routeFun_injective root src rev next hrev hconn hsrc hcyc v))

lemma routePerm_apply (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (t : Trees root src rev) :
    routePerm root src rev next hrev hconn hsrc hcyc v t =
      routeFun root src rev next hrev hconn hsrc hcyc v t := rfl

lemma routePerm_root (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) :
    routePerm root src rev next hrev hconn hsrc hcyc root = 1 := by
  ext t
  exact routeFun_root root src rev next hrev hconn hsrc hcyc t

lemma routePerm_comm (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (u v : V) :
    Commute (routePerm root src rev next hrev hconn hsrc hcyc u)
            (routePerm root src rev next hrev hconn hsrc hcyc v) := by
  rw [Commute, SemiconjBy]
  ext t
  apply Subtype.ext
  show (routeFun root src rev next hrev hconn hsrc hcyc u
        (routeFun root src rev next hrev hconn hsrc hcyc v t)).val =
       (routeFun root src rev next hrev hconn hsrc hcyc v
        (routeFun root src rev next hrev hconn hsrc hcyc u t)).val
  let t_v := routeFun root src rev next hrev hconn hsrc hcyc v t
  let t_u := routeFun root src rev next hrev hconn hsrc hcyc u t
  let t_uv := routeFun root src rev next hrev hconn hsrc hcyc u t_v
  let t_vu := routeFun root src rev next hrev hconn hsrc hcyc v t_u
  rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc v t with ⟨ws₁, h₁⟩
  rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc u t_v with ⟨ws₂, h₂⟩
  rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc u t with ⟨ws₃, h₃⟩
  rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc v t_u with ⟨ws₄, h₄⟩
  have h12 : FireSeq root src rev next (ws₁ ++ ws₂) (unitChip v + unitChip u, t.val)
      (unitChip root + unitChip root, t_uv.val) := by
    have ha := fireSeq_add_chips root src rev next (c₂ := unitChip u) h₁
    have hb := fireSeq_add_chips root src rev next (c₂ := unitChip root) h₂
    rw [add_comm (unitChip u) (unitChip root)] at hb
    exact fireSeq_append root src rev next ha hb
  have h34 : FireSeq root src rev next (ws₃ ++ ws₄) (unitChip v + unitChip u, t.val)
      (unitChip root + unitChip root, t_vu.val) := by
    have ha := fireSeq_add_chips root src rev next (c₂ := unitChip v) h₃
    have hb := fireSeq_add_chips root src rev next (c₂ := unitChip root) h₄
    rw [add_comm (unitChip u) (unitChip v)] at ha
    rw [add_comm (unitChip v) (unitChip root)] at hb
    exact fireSeq_append root src rev next ha hb
  have ht : IsTerminal root (unitChip root + unitChip root) := by
    intro w hw; simp [unitChip, hw]
  exact (Prod.mk.inj (fireSeq_confluence root src rev next h12 ht h34 ht)).2

/-! ### 4. Group homomorphism `act : Multiplicative (V → ℤ) →* Equiv.Perm Trees` -/

noncomputable def actHom (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) :
    Multiplicative (V → ℤ) →* Equiv.Perm (Trees root src rev) where
  toFun d := listProd (Finset.univ : Finset V).toList
    (fun v => (routePerm root src rev next hrev hconn hsrc hcyc v) ^ (Multiplicative.toAdd d v))
  map_one' := by
    simp only [toAdd_one, Pi.zero_apply, zpow_zero]
    exact listProd_one _
  map_mul' d₁ d₂ := by
    simp only [toAdd_mul, Pi.add_apply]
    have hsplit : (fun v => (routePerm root src rev next hrev hconn hsrc hcyc v) ^
        (Multiplicative.toAdd d₁ v + Multiplicative.toAdd d₂ v)) =
      (fun v => (routePerm root src rev next hrev hconn hsrc hcyc v) ^ (Multiplicative.toAdd d₁ v) *
        (routePerm root src rev next hrev hconn hsrc hcyc v) ^ (Multiplicative.toAdd d₂ v)) := by
      ext v; rw [zpow_add]
    rw [hsplit]
    exact listProd_mul_of_comm _ _ _ fun u _ v _ =>
      ((routePerm_comm root src rev next hrev hconn hsrc hcyc u v).zpow_left _).zpow_right _

lemma actHom_single (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (v : V) :
    actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (fun w : V => if w = v then (1 : ℤ) else 0)) =
      routePerm root src rev next hrev hconn hsrc hcyc v := by
  change listProd (Finset.univ : Finset V).toList
    (fun w => (routePerm root src rev next hrev hconn hsrc hcyc w) ^
      (if w = v then (1 : ℤ) else 0)) = _
  rw [listProd_eq_single (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ v))]
  · simp
  · intro w hne; simp [if_neg hne]

lemma actHom_root_smul (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (r : ℤ) :
    actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (fun w : V => if w = root then r else 0)) = 1 := by
  change listProd (Finset.univ : Finset V).toList
    (fun w => (routePerm root src rev next hrev hconn hsrc hcyc w) ^
      (if w = root then r else 0)) = 1
  rw [listProd_eq_single (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ root))]
  · simp [routePerm_root]
  · intro w hne; simp [if_neg hne]

lemma fireSeq_of_natChips (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) :
    ∀ k (c : V → ℕ) (t : Trees root src rev),
      (∑ w ∈ Finset.univ.erase root, c w) = k →
      ∃ ws c_fin, FireSeq root src rev next ws (c, t.val)
        (c_fin, (actHom root src rev next hrev hconn hsrc hcyc
          (Multiplicative.ofAdd (fun w => (c w : ℤ))) t).val) ∧
        IsTerminal root c_fin := by
  intro k
  induction k with
  | zero =>
    intro c t hsum
    have hterm : IsTerminal root c := by
      intro w hw
      exact (Finset.sum_eq_zero_iff.mp hsum) w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
    have hceq : (fun w => (c w : ℤ)) = (fun w => if w = root then (c root : ℤ) else 0) := by
      ext w
      by_cases hw : w = root
      · simp [hw]
      · simp [hw, hterm w hw]
    rw [hceq, actHom_root_smul]
    exact ⟨[], c, FireSeq.nil _, hterm⟩
  | succ k ih =>
    intro c t hsum
    have hne : ∃ v ∈ Finset.univ.erase root, 0 < c v := by
      by_contra hall
      push Not at hall
      have h0 : ∑ w ∈ Finset.univ.erase root, c w = 0 :=
        Finset.sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (hall w hw)
      omega
    rcases hne with ⟨v, hv_mem, hv_pos⟩
    let c' : V → ℕ := fun w => if w = v then c w - 1 else c w
    have hc_eq : c = unitChip v + c' := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [unitChip, c']; omega
      · simp [unitChip, c', if_neg hw]
    have hsum' : ∑ w ∈ Finset.univ.erase root, (unitChip root + c') w = k := by
      have h1 : ∑ w ∈ Finset.univ.erase root, (unitChip root + c') w =
          ∑ w ∈ Finset.univ.erase root, c' w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [unitChip, Finset.ne_of_mem_erase hw]
      rw [h1]
      have h2 := Finset.add_sum_erase (Finset.univ.erase root) c hv_mem
      have h3 := Finset.add_sum_erase (Finset.univ.erase root) c' hv_mem
      have hrest : ∑ w ∈ (Finset.univ.erase root).erase v, c' w =
          ∑ w ∈ (Finset.univ.erase root).erase v, c w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [c', Finset.ne_of_mem_erase hw]
      rw [hrest] at h3
      have hcv : c' v = c v - 1 := by simp [c']
      omega
    let t₁ := routePerm root src rev next hrev hconn hsrc hcyc v t
    rcases routeFun_fireSeq root src rev next hrev hconn hsrc hcyc v t with ⟨ws₁, hseq₁⟩
    rcases ih (unitChip root + c') t₁ hsum' with ⟨ws₂, c_fin, hseq₂, hterm⟩
    have h12 : FireSeq root src rev next (ws₁ ++ ws₂) (c, t.val)
        (c_fin, (actHom root src rev next hrev hconn hsrc hcyc
          (Multiplicative.ofAdd (fun w => ((unitChip root + c') w : ℤ))) t₁).val) := by
      rw [hc_eq]
      exact fireSeq_append root src rev next (fireSeq_add_chips root src rev next (c₂ := c') hseq₁) hseq₂
    have hact_eq :
        actHom root src rev next hrev hconn hsrc hcyc
          (Multiplicative.ofAdd (fun w => ((unitChip root + c') w : ℤ))) t₁ =
        actHom root src rev next hrev hconn hsrc hcyc
          (Multiplicative.ofAdd (fun w => (c w : ℤ))) t := by
      have hadd : (fun w => ((unitChip root + c') w : ℤ)) =
          (fun w => if w = root then (1 : ℤ) else 0) + (fun w => (c' w : ℤ)) := by
        ext w; simp [unitChip]
      have hadd2 : (fun w => (c w : ℤ)) =
          (fun w => (c' w : ℤ)) + (fun w => if w = v then (1 : ℤ) else 0) := by
        ext w; rw [hc_eq]; simp [unitChip]; split_ifs <;> ring
      dsimp only [t₁]
      rw [← actHom_single root src rev next hrev hconn hsrc hcyc v]
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← ofAdd_add, hadd, hadd2]
      rw [add_assoc, ofAdd_add, map_mul, actHom_root_smul, one_mul]
    rw [hact_eq] at h12
    exact ⟨ws₁ ++ ws₂, c_fin, h12, hterm⟩

lemma actHom_eq_of_fireSeq (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    {ws : List V} {c c_fin : V → ℕ} {t : Trees root src rev} {ρ_fin : V → Option A}
    (hseq : FireSeq root src rev next ws (c, t.val) (c_fin, ρ_fin))
    (hterm : IsTerminal root c_fin) :
    ρ_fin = (actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (fun w => (c w : ℤ))) t).val := by
  rcases fireSeq_of_natChips root src rev next hrev hconn hsrc hcyc
    (∑ w ∈ Finset.univ.erase root, c w) c t rfl with ⟨ws', c_fin', hseq', hterm'⟩
  exact congrArg Prod.snd (fireSeq_confluence root src rev next hseq hterm hseq' hterm')

lemma actHom_lap_single (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    {v : V} (hv : v ≠ root) :
    actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (lap src rev (fun w => if w = v then (1 : ℤ) else 0))) = 1 := by
  ext t
  rcases t.property.2.1 v hv with ⟨a₀, ha₀, hsrca₀⟩
  let c₀ : V → ℕ := fun u => if u = v then deg src v else 0
  let c_nbhd : V → ℕ := fun u => ∑ b ∈ outDarts src v, if src (rev b) = u then 1 else 0
  have hcycle_fire : ∀ k ≤ deg src v,
      ∃ ws, FireSeq root src rev next ws (c₀, t.val)
        ((fun u => (if u = v then deg src v - k else 0) +
                   ∑ j ∈ Finset.range k, if src (rev (next^[j + 1] a₀)) = u then 1 else 0),
         Function.update t.val v (some (next^[k] a₀))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_⟩
      have h1 : (fun u => (if u = v then deg src v - 0 else 0) +
          ∑ j ∈ Finset.range 0, if src (rev (next^[j + 1] a₀)) = u then 1 else 0) = c₀ := by
        ext u; simp [c₀]
      have h2 : Function.update t.val v (some (next^[0] a₀)) = t.val := by
        simp [ha₀]
      rw [h1, h2]
      exact FireSeq.nil _
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨ws, hseq⟩
      have hstep : FireStep root src rev next v
          ((fun u => (if u = v then deg src v - k else 0) +
                     ∑ j ∈ Finset.range k, if src (rev (next^[j + 1] a₀)) = u then 1 else 0),
           Function.update t.val v (some (next^[k] a₀)))
          ((fun u => (if u = v then deg src v - (k + 1) else 0) +
                     ∑ j ∈ Finset.range (k + 1), if src (rev (next^[j + 1] a₀)) = u then 1 else 0),
           Function.update t.val v (some (next^[k + 1] a₀))) := by
        refine ⟨hv, ?_, next^[k] a₀, by simp, ?_, ?_⟩
        · dsimp only; simp only [ite_true]; omega
        · ext u
          dsimp only
          rw [Finset.sum_range_succ, Function.iterate_succ_apply']
          have hite : (if u = src (rev (next (next^[k] a₀))) then (1 : ℕ) else 0) =
              (if src (rev (next (next^[k] a₀))) = u then 1 else 0) := by
            simp only [eq_comm]
          rw [hite]
          by_cases hu : u = v
          · subst hu; simp only [ite_true]; omega
          · simp only [if_neg hu]; omega
        · rw [Function.update_idem, Function.iterate_succ_apply']
      exact ⟨ws ++ [v], fireSeq_append root src rev next hseq (FireSeq.cons hstep (FireSeq.nil _))⟩
  rcases hcycle_fire (deg src v) le_rfl with ⟨ws_cyc, hseq_cyc⟩
  have hmid_c : (fun u => (if u = v then deg src v - deg src v else 0) +
      ∑ j ∈ Finset.range (deg src v), if src (rev (next^[j + 1] a₀)) = u then 1 else 0) = c_nbhd := by
    ext u
    simp only [Nat.sub_self, ite_self, zero_add, c_nbhd]
    have := sum_cycle_one src next hsrc hcyc a₀ (fun b => if src (rev b) = u then (1 : ℕ) else 0)
    rwa [hsrca₀] at this
  have hmid_ρ : Function.update t.val v (some (next^[deg src v] a₀)) = t.val := by
    have hper := iterate_next_deg src next hsrc hcyc a₀
    rw [hsrca₀] at hper
    rw [hper]
    exact Function.update_eq_self_iff.mpr ha₀.symm
  rw [hmid_c, hmid_ρ] at hseq_cyc
  rcases fireSeq_of_natChips root src rev next hrev hconn hsrc hcyc
    (∑ w ∈ Finset.univ.erase root, c_nbhd w) c_nbhd t rfl with ⟨ws_tail, c_fin, hseq_tail, hterm⟩
  have hfull := fireSeq_append root src rev next hseq_cyc hseq_tail
  have hact_eq := actHom_eq_of_fireSeq root src rev next hrev hconn hsrc hcyc hfull hterm
  have hlap_eq : lap src rev (fun w => if w = v then (1 : ℤ) else 0) =
      (fun u => (c₀ u : ℤ)) - (fun u => (c_nbhd u : ℤ)) := by
    ext u
    simp only [lap, Pi.sub_apply, c₀, c_nbhd]
    have hsum_nbhd : ((∑ b ∈ outDarts src v, if src (rev b) = u then 1 else 0 : ℕ) : ℤ) =
        ∑ a : A, if src a = u then (if src (rev a) = v then (1 : ℤ) else 0) else 0 := by
      push_cast
      rw [outDarts, Finset.sum_filter]
      refine Fintype.sum_equiv rev _ _ fun a => ?_
      rw [hrev]
      by_cases h1 : src (rev a) = u <;> by_cases h2 : src a = v <;> simp [h1, h2]
    have hsum_deg : ((if u = v then deg src v else 0 : ℕ) : ℤ) =
        ∑ a : A, if src a = u then (if u = v then (1 : ℤ) else 0) else 0 := by
      by_cases huv : u = v
      · subst huv; simp [deg, outDarts]
      · simp [if_neg huv]
    rw [hsum_nbhd, hsum_deg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have ht_eq : actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (fun u => (c_nbhd u : ℤ))) t =
      actHom root src rev next hrev hconn hsrc hcyc
        (Multiplicative.ofAdd (fun u => (c₀ u : ℤ))) t :=
    Subtype.ext hact_eq
  have h1 : actHom root src rev next hrev hconn hsrc hcyc
      (Multiplicative.ofAdd (lap src rev (fun w => if w = v then (1 : ℤ) else 0))) t = t := by
    have hsub : lap src rev (fun w => if w = v then (1 : ℤ) else 0) =
        -(fun u => (c_nbhd u : ℤ)) + (fun u => (c₀ u : ℤ)) := by
      rw [hlap_eq]; abel
    rw [hsub, ofAdd_add, map_mul, Equiv.Perm.mul_apply, ← ht_eq, ← Equiv.Perm.mul_apply,
        ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, Equiv.Perm.one_apply]
  exact h1

lemma actHom_lap_eq_one (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (f : V → ℤ) :
    actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (lap src rev f)) = 1 := by
  let g : V → ℤ := fun w => f w - f root
  have hlap_fg : lap src rev f = lap src rev g := by
    have : f = g + (fun _ => f root) := by ext w; simp [g]
    rw [this, lap_add, lap_const, add_zero]
  have hg_sum : g = ∑ v ∈ Finset.univ.erase root,
      (g v) • (fun w => if w = v then (1 : ℤ) else 0) := by
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w = root
    · rw [hw]
      have h0 : g root = 0 := by simp [g]
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun v hv => by simp [Ne.symm (Finset.ne_of_mem_erase hv)]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)).elim
  have hlap_sum : ∀ (S : Finset V) (h : V → V → ℤ),
      lap src rev (∑ v ∈ S, h v) = ∑ v ∈ S, lap src rev (h v) := by
    intro S h
    classical
    induction S using Finset.induction_on with
    | empty => ext w; simp [lap]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, lap_add, ih]
  rw [hlap_fg, hg_sum, hlap_sum]
  have hprod : ∀ (S : Finset V) (h : V → V → ℤ),
      (∀ v ∈ S, actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (h v)) = 1) →
      actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (∑ v ∈ S, h v)) = 1 := by
    intro S h hS
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, ofAdd_add, map_mul,
          hS x (Finset.mem_insert_self x S),
          ih (fun v hv => hS v (Finset.mem_insert_of_mem hv)), one_mul]
  refine hprod _ _ fun v hv => ?_
  rw [lap_smul]
  have hpow : ∀ (k : ℤ) (d : V → ℤ),
      actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (k • d)) =
      (actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd d)) ^ k := by
    intro k d
    have : Multiplicative.ofAdd (k • d) = (Multiplicative.ofAdd d) ^ k := rfl
    rw [this, map_zpow]
  rw [hpow, actHom_lap_single root src rev next hrev hconn hsrc hcyc (Finset.ne_of_mem_erase hv),
      one_zpow]

/-! ### 5. Combinatorial Transitivity and Freeness -/

lemma actHom_transitive (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (t u : Trees root src rev) :
    ∃ d : V → ℤ, actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd d) t = u := by
  classical
  have hk_ex : ∀ v, ∃ k : ℕ, v = root ∨
      ∃ a b, t.val v = some a ∧ u.val v = some b ∧ next^[k] a = b := by
    intro v
    by_cases hv : v = root
    · exact ⟨0, Or.inl hv⟩
    · rcases t.property.2.1 v hv with ⟨a, ha, hsrca⟩
      rcases u.property.2.1 v hv with ⟨b, hb, hsrcb⟩
      rcases hcyc a b (hsrca.trans hsrcb.symm) with ⟨k, hk⟩
      exact ⟨k, Or.inr ⟨a, b, ha, hb, hk⟩⟩
  let k : V → ℕ := fun v => if v = root then 0 else Classical.choose (hk_ex v)
  have hk_spec : ∀ v, v ≠ root → ∀ a b, t.val v = some a → u.val v = some b →
      next^[k v] a = b := by
    intro v hv a b ha hb
    have hspec := Classical.choose_spec (hk_ex v)
    rcases hspec with hroot | ⟨a', b', ha', hb', hnext⟩
    · exact (hv hroot).elim
    · rw [ha] at ha'; rw [hb] at hb'
      cases ha'; cases hb'
      simpa [k, if_neg hv] using hnext
  rcases exists_superharmonic root src rev hrev hconn with ⟨n, hn_root, hn_lap⟩
  let C : ℕ := Finset.univ.sup (fun v => inChips src rev next t.val k v)
  let m : V → ℕ := fun v => k v + C * n v * deg src v
  have hm_root : m root = 0 := by simp [m, k, hn_root]
  have hin_m : ∀ v : V,
      inChips src rev next t.val m v =
      inChips src rev next t.val k v +
        C * ∑ a ∈ outDarts src v, n (src (rev a)) := by
    intro v
    unfold inChips
    have hsplit : ∀ w : V,
        (match t.val w with
          | none => 0
          | some a => ∑ j ∈ Finset.range (m w), if src (rev (next^[j + 1] a)) = v then 1 else 0) =
        (match t.val w with
          | none => 0
          | some a => ∑ j ∈ Finset.range (k w), if src (rev (next^[j + 1] a)) = v then 1 else 0) +
        C * n w * ∑ b ∈ outDarts src w, if src (rev b) = v then 1 else 0 := by
      intro w
      by_cases hw : w = root
      · subst hw
        rw [t.property.1, hn_root]
        simp
      · rcases t.property.2.1 w hw with ⟨a, ha, hsrca⟩
        rw [ha]
        dsimp only
        have hmw : m w = k w + (C * n w) * deg src (src a) := by
          dsimp only [m]; rw [hsrca]
        rw [hmw, sum_cycle_decomp src next hsrc hcyc a (k w) (C * n w)
          (fun b => if src (rev b) = v then 1 else 0)]
        rw [hsrca, smul_eq_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have hrev_sum : ∑ w : V, C * n w * ∑ b ∈ outDarts src w, (if src (rev b) = v then 1 else 0) =
        C * ∑ a ∈ outDarts src v, n (src (rev a)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum, outDarts, Finset.sum_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ b : A,
          (∑ w : V, if src b = w then n w * (if src (rev b) = v then 1 else 0) else 0) =
          if src (rev b) = v then n (src b) else 0 := by
        intro b
        rw [Finset.sum_ite_eq Finset.univ (src b)]
        simp only [Finset.mem_univ, ite_true]
        split_ifs <;> simp
      simp_rw [h1]
      refine Fintype.sum_equiv rev _ _ fun a => ?_
      rw [hrev]
    exact hrev_sum
  have hm_ge : ∀ v : V, v ≠ root → inChips src rev next t.val m v ≤ m v := by
    intro v hv
    have hlap_v : 1 ≤ (deg src v : ℤ) * (n v : ℤ) - ∑ a ∈ outDarts src v, (n (src (rev a)) : ℤ) := by
      have := hn_lap v hv
      rwa [lap_eq_deg_sub] at this
    have hC_ge : inChips src rev next t.val k v ≤ C :=
      Finset.le_sup (f := fun v => inChips src rev next t.val k v) (Finset.mem_univ v)
    have hmul_z : (C : ℤ) ≤ (C : ℤ) * ((deg src v : ℤ) * (n v : ℤ) -
        ∑ a ∈ outDarts src v, (n (src (rev a)) : ℤ)) := by
      have hC0 : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
      nlinarith
    have hgoal_z : (inChips src rev next t.val m v : ℤ) ≤ (m v : ℤ) := by
      rw [hin_m v]
      dsimp only [m]
      push_cast
      have hC_z : (inChips src rev next t.val k v : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC_ge
      have hk_z : (0 : ℤ) ≤ (k v : ℤ) := Int.natCast_nonneg _
      linarith
    exact_mod_cast hgoal_z
  let c : V → ℕ := fun v => if v = root then 0 else m v - inChips src rev next t.val m v
  have hc_eq : ∀ v, v ≠ root → c v + inChips src rev next t.val m v = m v := by
    intro v hv
    simp only [c, if_neg hv]
    exact Nat.sub_add_cancel (hm_ge v hv)
  let BoundOK (r : ℕ) : Prop :=
    ∃ ws s_end, ws.length = r ∧ FireSeq root src rev next ws (c, t.val) s_end ∧
      ∀ w, ws.count w ≤ m w
  have hsum_m : ∀ r, BoundOK r → r ≤ ∑ w : V, m w := by
    rintro r ⟨ws, _, rfl, _, hle⟩
    rw [list_length_eq_sum_count ws]
    exact Finset.sum_le_sum fun w _ => hle w
  have hex_max : ∃ r, BoundOK r ∧ ∀ r', BoundOK r' → r' ≤ r := by
    let S := (Finset.range (∑ w : V, m w + 1)).filter (fun r => BoundOK r)
    have h0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos _, [], (c, t.val), rfl, FireSeq.nil _, fun _ => Nat.zero_le _⟩
    rcases Finset.exists_max_image S id ⟨0, h0⟩ with ⟨r, hr_mem, hr_max⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr_mem
    refine ⟨r, hr_mem.2, fun r' hr' => ?_⟩
    have hmem' : r' ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hsum_m r' hr'), hr'⟩
    exact hr_max r' hmem'
  rcases hex_max with ⟨r_max, ⟨ws, ⟨c_end, ρ_end⟩, hlen_max, hseq, hle_m⟩, hmax⟩
  rcases fireSeq_conservation root src rev next hseq with ⟨_, hrot_end, hcons_end⟩
  have hfull_count : ∀ w : V, ws.count w = m w := by
    let U : Finset V := Finset.univ.filter (fun w => ws.count w < m w)
    have hU_empty : U = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨v₀, hv₀⟩
      have hU_no_root : root ∉ U := by simp [U, hm_root]
      have hU_zero : ∀ v ∈ U, c_end v = 0 := by
        intro v hv
        have hv_lt : ws.count v < m v := (Finset.mem_filter.mp hv).2
        have hv_ne : v ≠ root := fun h => hU_no_root (h ▸ hv)
        by_contra hpos_ne
        have hpos : 0 < c_end v := Nat.pos_of_ne_zero hpos_ne
        have hρ_end := fireSeq_isConfig root src rev next hsrc (isConfig_of_tree root src rev t) hseq
        rcases hρ_end.2 v hv_ne with ⟨a, ha, _⟩
        let c' : V → ℕ := fun z =>
          (if z = v then c_end z - 1 else c_end z) + (if z = src (rev (next a)) then 1 else 0)
        let ρ' : V → Option A := Function.update ρ_end v (some (next a))
        have hstep : FireStep root src rev next v (c_end, ρ_end) (c', ρ') :=
          ⟨hv_ne, hpos, a, ha, rfl, rfl⟩
        have hseq' := fireSeq_append root src rev next hseq (FireSeq.cons hstep (FireSeq.nil _))
        have hok' : BoundOK (r_max + 1) := by
          refine ⟨ws ++ [v], (c', ρ'), by simp [hlen_max], hseq', fun w => ?_⟩
          rw [List.count_append]
          by_cases hw : w = v
          · subst hw; simp only [List.count_singleton_self]; omega
          · have h0 : [v].count w = 0 := List.count_eq_zero.mpr (by simp [hw])
            rw [h0, add_zero]
            exact hle_m w
        have := hmax (r_max + 1) hok'
        omega
      let f : V → ℕ := fun w => ws.count w
      have hdiff_eq : ∀ v ∈ U,
          m v - f v = inChips src rev next t.val m v - inChips src rev next t.val f v := by
        intro v hv
        have hv_ne : v ≠ root := fun h => hU_no_root (h ▸ hv)
        have h1 := hcons_end v
        rw [hU_zero v hv, zero_add] at h1
        have h2 := hc_eq v hv_ne
        have h3 : f v ≤ m v := hle_m v
        have h4 : inChips src rev next t.val f v ≤ inChips src rev next t.val m v := by
          unfold inChips
          refine Finset.sum_le_sum fun w _ => ?_
          cases t.val w with
          | none => exact le_rfl
          | some a => exact Finset.sum_le_sum_of_subset (Finset.range_mono (hle_m w))
        have h1' : f v = c v + inChips src rev next t.val f v := h1
        omega
      have hunfired_in_U : ∀ w ∈ U, ∀ a, t.val w = some a →
          ∀ j, f w ≤ j → j < m w → src (rev (next^[j + 1] a)) ∈ U := by
        have hsum_eq :
            ∑ v ∈ U, (m v - f v) =
            ∑ w ∈ U, match t.val w with
              | none => 0
              | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                  if src (rev (next^[j + 1] a)) ∈ U then 1 else 0 := by
          calc ∑ v ∈ U, (m v - f v)
              = ∑ v ∈ U, (inChips src rev next t.val m v - inChips src rev next t.val f v) :=
                Finset.sum_congr rfl hdiff_eq
            _ = ∑ v ∈ U, ∑ w : V, match t.val w with
                  | none => 0
                  | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                      if src (rev (next^[j + 1] a)) = v then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                unfold inChips
                have hle_w : ∀ w : V,
                    (match t.val w with
                      | none => 0
                      | some a => ∑ j ∈ Finset.range (f w),
                          if src (rev (next^[j + 1] a)) = v then 1 else 0) ≤
                    (match t.val w with
                      | none => 0
                      | some a => ∑ j ∈ Finset.range (m w),
                          if src (rev (next^[j + 1] a)) = v then 1 else 0) := by
                  intro w
                  cases t.val w with
                  | none => exact le_rfl
                  | some a => exact Finset.sum_le_sum_of_subset (Finset.range_mono (hle_m w))
                rw [← Finset.sum_tsub_distrib _ (fun w _ => hle_w w)]
                refine Finset.sum_congr rfl fun w _ => ?_
                cases t.val w with
                | none => simp
                | some a =>
                  dsimp only
                  have hfw : f w ≤ m w := hle_m w
                  have hico : Finset.range (m w) = Finset.range (f w) ∪ Finset.Ico (f w) (m w) := by
                    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
                  have hdisj : Disjoint (Finset.range (f w)) (Finset.Ico (f w) (m w)) := by
                    rw [Finset.disjoint_left]
                    intro j hj1 hj2
                    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
                  rw [hico, Finset.sum_union hdisj, Nat.add_sub_cancel_left]
            _ = ∑ w : V, match t.val w with
                  | none => 0
                  | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                      if src (rev (next^[j + 1] a)) ∈ U then 1 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                cases t.val w with
                | none => simp
                | some a =>
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hmem : src (rev (next^[j + 1] a)) ∈ U
                  · rw [if_pos hmem, Finset.sum_ite_eq U (src (rev (next^[j + 1] a))), if_pos hmem]
                  · rw [if_neg hmem, Finset.sum_ite_eq U (src (rev (next^[j + 1] a))), if_neg hmem]
            _ = ∑ w ∈ U, match t.val w with
                  | none => 0
                  | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                      if src (rev (next^[j + 1] a)) ∈ U then 1 else 0 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ U) fun w _ hw_not => ?_
                have hfeq : f w = m w := by
                  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw_not
                  exact le_antisymm (hle_m w) hw_not
                cases t.val w with
                | none => rfl
                | some a => simp [hfeq]
        have hcard_eq : ∀ w ∈ U,
            m w - f w = match t.val w with
              | none => 0
              | some a => ∑ _j ∈ Finset.Ico (f w) (m w), 1 := by
          intro w hw
          have hw_ne : w ≠ root := fun h => hU_no_root (h ▸ hw)
          rcases t.property.2.1 w hw_ne with ⟨a, ha, _⟩
          rw [ha]
          simp [Nat.card_Ico]
        have hterm_le : ∀ w ∈ U,
            (match t.val w with
              | none => 0
              | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                  if src (rev (next^[j + 1] a)) ∈ U then 1 else 0) ≤ m w - f w := by
          intro w hw
          rw [hcard_eq w hw]
          cases t.val w with
          | none => exact le_rfl
          | some a =>
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> omega
        intro w hw a ha j hj1 hj2
        have hweq :
            (match t.val w with
              | none => 0
              | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                  if src (rev (next^[j + 1] a)) ∈ U then 1 else 0) = m w - f w := by
          by_contra hne_w
          have hlt_w : (match t.val w with
              | none => 0
              | some a => ∑ j ∈ Finset.Ico (f w) (m w),
                  if src (rev (next^[j + 1] a)) ∈ U then 1 else 0) < m w - f w :=
            lt_of_le_of_ne (hterm_le w hw) hne_w
          have hlt_sum : (∑ x ∈ U, match t.val x with
              | none => 0
              | some a => ∑ j ∈ Finset.Ico (f x) (m x),
                  if src (rev (next^[j + 1] a)) ∈ U then 1 else 0) < ∑ x ∈ U, (m x - f x) :=
            Finset.sum_lt_sum hterm_le ⟨w, hw, hlt_w⟩
          omega
        rw [hcard_eq w hw, ha] at hweq
        dsimp only at hweq
        by_contra hnot_mem
        have hlt_j : (if src (rev (next^[j + 1] a)) ∈ U then 1 else 0) < 1 := by
          rw [if_neg hnot_mem]; omega
        have hlt_s : (∑ i ∈ Finset.Ico (f w) (m w),
            if src (rev (next^[i + 1] a)) ∈ U then 1 else 0) <
            ∑ _i ∈ Finset.Ico (f w) (m w), 1 :=
          Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega)
            ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hlt_j⟩
        omega
      have hU_closed : ∀ w ∈ U, parent root src rev u.val w ∈ U := by
        intro w hw
        have hw_ne : w ≠ root := fun h => hU_no_root (h ▸ hw)
        have hw_lt : f w < m w := (Finset.mem_filter.mp hw).2
        rcases t.property.2.1 w hw_ne with ⟨a, ha, hsrca⟩
        rcases u.property.2.1 w hw_ne with ⟨b, hb, _⟩
        have hlast := hunfired_in_U w hw a ha (m w - 1) (by omega) (by omega)
        have hsub : m w - 1 + 1 = m w := Nat.sub_add_cancel (by omega)
        rw [hsub] at hlast
        have hnext_m : next^[m w] a = b := by
          have hmw : m w = k w + (C * n w) * deg src (src a) := by
            dsimp only [m]; rw [hsrca]
          rw [hmw, iterate_next_add_mul_deg src next hsrc hcyc a (k w) (C * n w)]
          exact hk_spec w hw_ne a b ha hb
        rw [hnext_m] at hlast
        simpa [parent, hb] using hlast
      have hiter_U : ∀ j, (parent root src rev u.val)^[j] v₀ ∈ U := by
        intro j
        induction j with
        | zero => exact hv₀
        | succ j ih => rw [Function.iterate_succ_apply']; exact hU_closed _ ih
      rcases u.property.2.2 v₀ with ⟨j, hj⟩
      exact hU_no_root (hj ▸ hiter_U j)
    intro w
    by_contra hne
    have hlt : ws.count w < m w := lt_of_le_of_ne (hle_m w) hne
    have hmem : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩
    rw [hU_empty] at hmem
    exact Finset.notMem_empty w hmem
  have hterm_end : IsTerminal root c_end := by
    intro v hv
    have h1 := hcons_end v
    have h2 : (fun w => ws.count w) = m := funext hfull_count
    rw [h2, hfull_count v] at h1
    have h3 := hc_eq v hv
    omega
  have hrot_u : ρ_end = u.val := by
    funext v
    rw [hrot_end v, hfull_count v]
    by_cases hv : v = root
    · subst hv; rw [t.property.1, u.property.1]; rfl
    · rcases t.property.2.1 v hv with ⟨a, ha, hsrca⟩
      rcases u.property.2.1 v hv with ⟨b, hb, _⟩
      rw [ha, hb]
      simp only [Option.map_some, Option.some.injEq]
      have hmw : m v = k v + (C * n v) * deg src (src a) := by
        dsimp only [m]; rw [hsrca]
      rw [hmw, iterate_next_add_mul_deg src next hsrc hcyc a (k v) (C * n v)]
      exact hk_spec v hv a b ha hb
  refine ⟨fun w => (c w : ℤ), ?_⟩
  apply Subtype.ext
  rw [← hrot_u]
  exact (actHom_eq_of_fireSeq root src rev next hrev hconn hsrc hcyc hseq hterm_end).symm

lemma ker_actHom_iff (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (d : V → ℤ) (t : Trees root src rev) :
    actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd d) t = t ↔
    ∃ (r : ℤ) (g : V → ℤ), d = (fun w => if w = root then r else 0) + lap src rev g := by
  constructor
  · intro hfix
    rcases exists_superharmonic root src rev hrev hconn with ⟨n, hn_root, hn_lap⟩
    let C : ℕ := Finset.univ.sup (fun v => (-d v).toNat)
    let d_shift : V → ℤ := fun v =>
      if v = root then 0 else d v + (C : ℤ) * lap src rev (fun w => (n w : ℤ)) v
    have hd_nonneg : ∀ v, 0 ≤ d_shift v := by
      intro v
      by_cases hv : v = root
      · simp [d_shift, hv]
      · simp only [d_shift, if_neg hv]
        have h1 : (-d v).toNat ≤ C :=
          Finset.le_sup (f := fun v => (-d v).toNat) (Finset.mem_univ v)
        have h2 : -d v ≤ (C : ℤ) := by omega
        have h3 : 1 ≤ lap src rev (fun w => (n w : ℤ)) v := hn_lap v hv
        have hC0 : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
        nlinarith
    let c : V → ℕ := fun v => (d_shift v).toNat
    have hc_cast : (fun v => (c v : ℤ)) = d_shift := by
      ext v; exact Int.toNat_of_nonneg (hd_nonneg v)
    have hd_rel : d_shift = d + (C : ℤ) • lap src rev (fun w => (n w : ℤ)) +
        (fun w => if w = root then -(d root + (C : ℤ) * lap src rev (fun w => (n w : ℤ)) root) else 0) := by
      ext v
      by_cases hv : v = root
      · subst hv; simp [d_shift]
      · simp [d_shift, if_neg hv]
    have hact_c : actHom root src rev next hrev hconn hsrc hcyc
        (Multiplicative.ofAdd (fun v => (c v : ℤ))) t = t := by
      rw [hc_cast, hd_rel, ofAdd_add, ofAdd_add, map_mul, map_mul,
          actHom_root_smul, mul_one, ← lap_smul, actHom_lap_eq_one, mul_one, hfix]
    rcases fireSeq_of_natChips root src rev next hrev hconn hsrc hcyc
      (∑ w ∈ Finset.univ.erase root, c w) c t rfl with ⟨ws, c_fin, hseq, hterm⟩
    rw [hact_c] at hseq
    rcases fireSeq_conservation root src rev next hseq with ⟨hroot_ws, hrot_t, hcons_t⟩
    have hdvd : ∀ v, v ≠ root → deg src v ∣ ws.count v := by
      intro v hv
      rcases t.property.2.1 v hv with ⟨a, ha, hsrca⟩
      have h1 := hrot_t v
      rw [ha] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have hd := (iterate_next_eq_self_iff_dvd src next hsrc hcyc a (ws.count v)).mp h1.symm
      rwa [hsrca] at hd
    let q : V → ℕ := fun v => if v = root then 0 else ws.count v / deg src v
    have hcount_eq : ∀ v, ws.count v = q v * deg src v := by
      intro v
      by_cases hv : v = root
      · subst hv; simp [q, hroot_ws]
      · simp only [q, if_neg hv]
        exact (Nat.div_mul_cancel (hdvd v hv)).symm
    have hin_q : ∀ v : V,
        inChips src rev next t.val (fun w => ws.count w) v =
        ∑ a ∈ outDarts src v, q (src (rev a)) := by
      intro v
      unfold inChips
      have hterm_w : ∀ w : V,
          (match t.val w with
            | none => 0
            | some a => ∑ j ∈ Finset.range (ws.count w),
                if src (rev (next^[j + 1] a)) = v then 1 else 0) =
          q w * ∑ b ∈ outDarts src w, if src (rev b) = v then 1 else 0 := by
        intro w
        by_cases hw : w = root
        · subst hw; rw [t.property.1]; simp [q]
        · rcases t.property.2.1 w hw with ⟨a, ha, hsrca⟩
          rw [ha]
          dsimp only
          have hcw : ws.count w = 0 + q w * deg src (src a) := by
            rw [zero_add, hsrca]; exact hcount_eq w
          rw [hcw, sum_cycle_decomp src next hsrc hcyc a 0 (q w)
            (fun b => if src (rev b) = v then 1 else 0)]
          simp [hsrca]
      simp_rw [hterm_w, Finset.mul_sum, outDarts, Finset.sum_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ b : A,
          (∑ w : V, if src b = w then q w * (if src (rev b) = v then 1 else 0) else 0) =
          if src (rev b) = v then q (src b) else 0 := by
        intro b
        rw [Finset.sum_ite_eq Finset.univ (src b)]
        simp only [Finset.mem_univ, ite_true]
        split_ifs <;> simp
      simp_rw [h1]
      refine Fintype.sum_equiv rev _ _ fun a => ?_
      rw [hrev]
    have hc_lap : ∀ v, v ≠ root → (c v : ℤ) = lap src rev (fun w => (q w : ℤ)) v := by
      intro v hv
      have h1 := hcons_t v
      rw [hterm v hv, zero_add, hcount_eq v, hin_q v] at h1
      rw [lap_eq_deg_sub]
      have h1z : (q v : ℤ) * (deg src v : ℤ) =
          (c v : ℤ) + ∑ a ∈ outDarts src v, (q (src (rev a)) : ℤ) := by
        exact_mod_cast h1
      linarith
    let g : V → ℤ := (fun w => (q w : ℤ)) - (C : ℤ) • (fun w => (n w : ℤ))
    refine ⟨d root - lap src rev g root, g, ?_⟩
    ext v
    by_cases hv : v = root
    · subst hv; simp
    · have h1 := hc_lap v hv
      have hcv : (c v : ℤ) = d_shift v := congrFun hc_cast v
      rw [hcv] at h1
      simp only [d_shift, if_neg hv] at h1
      simp only [Pi.add_apply, if_neg hv, zero_add, g, lap_sub, lap_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith
  · rintro ⟨r, g, rfl⟩
    rw [ofAdd_add, map_mul, actHom_root_smul, actHom_lap_eq_one, one_mul, Equiv.Perm.one_apply]

/-! ### 6. Bicycles = 2-torsion, freeness, and XOR homomorphism -/

omit [Fintype V] in
lemma halfCut_double (s : V → Bool) (hs : Bike root src rev s) :
    halfCut src rev s + halfCut src rev s = signedCut src rev s := by
  ext v
  simp only [Pi.add_apply, halfCut]
  rcases hs.2 v with ⟨k, hk⟩
  have h2k : signedCut src rev s v = 2 * k := by omega
  rw [h2k, Int.mul_ediv_cancel_left k (by decide)]
  ring

lemma actHom_two_torsion_iff (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (d : V → ℤ) :
    actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (d + d)) = 1 ↔
    ∃ s : V → Bool, Bike root src rev s ∧
      actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd d) =
        actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (halfCut src rev s)) := by
  constructor
  · intro h2
    by_cases hne : Nonempty (Trees root src rev)
    · rcases hne with ⟨t₀⟩
      have hfix : actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (d + d)) t₀ = t₀ := by
        rw [h2, Equiv.Perm.one_apply]
      rcases (ker_actHom_iff root src rev next hrev hconn hsrc hcyc (d + d) t₀).mp hfix with ⟨r, f, hdd⟩
      have hr_eq : r = 2 * ∑ v : V, d v := by
        have hsum : ∑ v : V, (d + d) v = ∑ v : V, ((if v = root then r else 0) + lap src rev f v) :=
          Finset.sum_congr rfl fun v _ => congrFun hdd v
        rw [Finset.sum_add_distrib, sum_lap_eq_zero src rev f, add_zero] at hsum
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply,
          Finset.sum_add_distrib] at hsum
        linarith
      let f' : V → ℤ := fun v => f v - f root
      have hlap_f' : lap src rev f' = lap src rev f := by
        have : f = f' + (fun _ => f root) := by ext v; simp [f']
        conv_rhs => rw [this, lap_add, lap_const, add_zero]
      let s : V → Bool := fun v => decide (f' v % 2 ≠ 0)
      let q : V → ℤ := fun v => f' v / 2
      have hs_root : s root = false := by simp [s, f']
      have hf'_decomp : f' = (2 : ℤ) • q + (fun v => mark (s v)) := by
        ext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, s, mark]
        by_cases h0 : f' v % 2 = 0
        · simp [h0]; omega
        · simp [h0]; omega
      let d' : V → ℤ := d - (fun v => if v = root then ∑ w : V, d w else 0)
      have h2d' : (2 : ℤ) • d' = lap src rev f' := by
        rw [hlap_f']
        ext v
        have hv := congrFun hdd v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d'] at hv ⊢
        rw [hr_eq] at hv
        split_ifs at hv ⊢ <;> linarith
      have hcut_eq : signedCut src rev s = (2 : ℤ) • (d' - lap src rev q) := by
        rw [signedCut_eq_lap]
        have : (fun v => mark (s v)) = f' - (2 : ℤ) • q := by
          rw [hf'_decomp]; abel
        rw [this, lap_sub, lap_smul, ← h2d']
        ext v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hbike : Bike root src rev s := by
        refine ⟨hs_root, fun v => ?_⟩
        refine ⟨(d' - lap src rev q) v, ?_⟩
        have hv := congrFun hcut_eq v
        simp only [Pi.smul_apply, smul_eq_mul] at hv
        linarith
      have hhalf : halfCut src rev s = d' - lap src rev q := by
        ext v
        simp only [halfCut]
        have hv := congrFun hcut_eq v
        simp only [Pi.smul_apply, smul_eq_mul] at hv
        rw [hv, Int.mul_ediv_cancel_left _ (by decide)]
      refine ⟨s, hbike, ?_⟩
      have hd_eq : d = halfCut src rev s +
          (fun v => if v = root then ∑ w : V, d w else 0) + lap src rev q := by
        rw [hhalf]; dsimp only [d']; abel
      rw [hd_eq, ofAdd_add, ofAdd_add, map_mul, map_mul,
          actHom_root_smul, actHom_lap_eq_one, mul_one, mul_one]
    · refine ⟨fun _ => false, ⟨rfl, fun v => ⟨0, by simp [signedCut, mark]⟩⟩, ?_⟩
      ext t
      exact (hne ⟨t⟩).elim
  · rintro ⟨s, hs, heq⟩
    rw [ofAdd_add, map_mul, heq, ← map_mul, ← ofAdd_add,
        halfCut_double root src rev s hs, signedCut_eq_lap, actHom_lap_eq_one]

lemma actHom_bike_free (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (s : V → Bool) (hs : Bike root src rev s) (t : Trees root src rev) :
    actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (halfCut src rev s)) t = t ↔
    ∀ v, s v = false := by
  constructor
  · intro hfix
    rcases (ker_actHom_iff root src rev next hrev hconn hsrc hcyc (halfCut src rev s) t).mp hfix with
      ⟨r, g, hhalf⟩
    have hr0 : r = 0 := by
      have h2sum : 2 * ∑ v : V, halfCut src rev s v = 0 := by
        rw [two_mul, ← Finset.sum_add_distrib]
        have : ∀ v, halfCut src rev s v + halfCut src rev s v = signedCut src rev s v :=
          fun v => congrFun (halfCut_double root src rev s hs) v
        simp_rw [this, signedCut_eq_lap]
        exact sum_lap_eq_zero src rev _
      have hsum : ∑ v : V, halfCut src rev s v = r := by
        have h1 : ∑ v : V, halfCut src rev s v =
            ∑ v : V, ((if v = root then r else 0) + lap src rev g v) :=
          Finset.sum_congr rfl fun v _ => congrFun hhalf v
        rw [h1, Finset.sum_add_distrib, sum_lap_eq_zero src rev g, add_zero]
        simp
      linarith
    have hlap_eq : lap src rev (fun v => mark (s v) - 2 * g v) = 0 := by
      have h1 : (fun v => mark (s v) - 2 * g v) = (fun v => mark (s v)) - (2 : ℤ) • g := by
        ext v; simp
      rw [h1, lap_sub, lap_smul, ← signedCut_eq_lap, ← halfCut_double root src rev s hs, hhalf, hr0]
      ext v
      simp only [ite_self, Pi.add_apply, zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      ring
    have hconst := (lap_eq_zero_iff_const root src rev hrev hconn _).mp hlap_eq
    intro v
    have hv := hconst v
    have hs_r : mark (s root) = 0 := by simp [hs.1, mark]
    rw [hs_r] at hv
    cases hsb : s v with
    | false => rfl
    | true =>
      rw [hsb] at hv
      simp only [mark, ite_true] at hv
      omega
  · intro hall
    have h0 : halfCut src rev s = 0 := by
      ext v
      simp [halfCut, signedCut, hall, mark]
    rw [h0, ofAdd_zero, map_one, Equiv.Perm.one_apply]

lemma actHom_bike_xor (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (Adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (s u : V → Bool) (hs : Bike root src rev s) (hu : Bike root src rev u) :
    Bike root src rev (fun v => xor (s v) (u v)) ∧
    actHom root src rev next hrev hconn hsrc hcyc
        (Multiplicative.ofAdd (halfCut src rev (fun v => xor (s v) (u v)))) =
      actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (halfCut src rev s)) *
      actHom root src rev next hrev hconn hsrc hcyc (Multiplicative.ofAdd (halfCut src rev u)) := by
  have hmark_xor : (fun v => mark (xor (s v) (u v))) =
      (fun v => mark (s v)) + (fun v => mark (u v)) -
      (2 : ℤ) • (fun v => mark (s v && u v)) := by
    ext v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mark]
    cases s v <;> cases u v <;> norm_num
  have hcut_xor : signedCut src rev (fun v => xor (s v) (u v)) =
      signedCut src rev s + signedCut src rev u -
      (2 : ℤ) • lap src rev (fun v => mark (s v && u v)) := by
    rw [signedCut_eq_lap, hmark_xor, lap_sub, lap_add, lap_smul]
    rfl
  have hbike_xor : Bike root src rev (fun v => xor (s v) (u v)) := by
    refine ⟨by simp [hs.1, hu.1], fun v => ?_⟩
    rcases hs.2 v with ⟨ks, hks⟩
    rcases hu.2 v with ⟨ku, hku⟩
    refine ⟨ks + ku - lap src rev (fun w => mark (s w && u w)) v, ?_⟩
    have hv := congrFun hcut_xor v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    linarith
  have hhalf_xor : halfCut src rev (fun v => xor (s v) (u v)) =
      halfCut src rev s + halfCut src rev u - lap src rev (fun w => mark (s w && u w)) := by
    ext v
    simp only [halfCut, Pi.sub_apply, Pi.add_apply]
    rcases hs.2 v with ⟨ks, hks⟩
    rcases hu.2 v with ⟨ku, hku⟩
    have hv := congrFun hcut_xor v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    have hks' : signedCut src rev s v = 2 * ks := by omega
    have hku' : signedCut src rev u v = 2 * ku := by omega
    have hxor' : signedCut src rev (fun w => xor (s w) (u w)) v =
        2 * (ks + ku - lap src rev (fun w => mark (s w && u w)) v) := by linarith
    rw [hks', hku', hxor',
        Int.mul_ediv_cancel_left _ (by decide),
        Int.mul_ediv_cancel_left _ (by decide),
        Int.mul_ediv_cancel_left _ (by decide)]
  refine ⟨hbike_xor, ?_⟩
  rw [hhalf_xor, sub_eq_add_neg, ofAdd_add, ofAdd_add, map_mul, map_mul]
  have hneg_lap : -lap src rev (fun w => mark (s w && u w)) =
      lap src rev ((-1 : ℤ) • (fun w => mark (s w && u w))) := by
    rw [lap_smul]; ext v; simp
  rw [hneg_lap, actHom_lap_eq_one, mul_one]

end Core

end MO97282Proof

theorem OMA.solution : type_of% @OMA.S_mo_97282.main := by
  intro V A _ _ _ root src rev next hrev _hpair hconn hsrc hcyc
  refine ⟨MO97282Proof.actHom root src rev next hrev hconn hsrc hcyc, ?_, ?_, ?_, ?_, ?_⟩
  · intro v t
    have hs := MO97282Proof.actHom_single root src rev next hrev hconn hsrc hcyc v
    rw [hs]
    exact MO97282Proof.step_reaches_routeFun root src rev next hrev hconn hsrc hcyc v t
  · exact MO97282Proof.actHom_transitive root src rev next hrev hconn hsrc hcyc
  · exact MO97282Proof.actHom_two_torsion_iff root src rev next hrev hconn hsrc hcyc
  · exact MO97282Proof.actHom_bike_free root src rev next hrev hconn hsrc hcyc
  · exact MO97282Proof.actHom_bike_xor root src rev next hrev hconn hsrc hcyc
