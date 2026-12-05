import OMAStatements.S_mo_496436
import Mathlib

/-! The one-sided period-doubling word generates a compact minimal aperiodic
subshift. Its substitution sends a shift by n of the seed to a shift by 2n.
Consequently every sequence of return times to the seed also returns there
at the doubled times. -/

namespace OMA.PeriodDoubling

open Set Filter Topology

private abbrev Seq := ℕ → Bool
private noncomputable local instance : MetricSpace Seq := PiNat.metricSpace (E := fun _ => Bool)

private def word (i : ℕ) : Bool :=
  if i % 2 = 0 then false else !(word (i/2))
termination_by i
decreasing_by omega

private lemma even_bit (i : ℕ) : word (2*i) = false := by
  rw [word]; simp
private lemma odd_bit (i : ℕ) : word (2*i+1) = !(word i) := by
  rw [word]; simp [show (2*i+1)/2=i by omega]
private lemma bit_zero : word 0 = false := even_bit 0
private lemma bit_one : word 1 = true := by simpa [bit_zero] using odd_bit 0

private def shift (n : ℕ) (x : Seq) : Seq := fun i => x (n+i)
private lemma shift_cont (n : ℕ) : Continuous (shift n) :=
  continuous_pi fun i => continuous_apply (n+i)
private lemma shift_add (n m : ℕ) (x : Seq) : shift n (shift m x) = shift (m+n) x := by
  funext i; simp [shift, Nat.add_assoc]
private lemma shift_zero (x : Seq) : shift 0 x = x := by ext i; simp [shift]

/-- Each prefix of length m repeats at all multiples of 2^m. -/
private lemma repeat_prefix (m t i : ℕ) (hi : i < m) :
    word (2^m*t+i) = word i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [show i=2*j by omega, show 2^(m+1)*t+2*j=2*(2^m*t+j) by ring, even_bit, even_bit]
    · rw [show i=2*j+1 by omega, show 2^(m+1)*t+(2*j+1)=2*(2^m*t+j)+1 by ring,
        odd_bit, odd_bit, ih j (by omega)]

private lemma word_no_period (n : ℕ) (hn : 0 < n) : shift n word ≠ word := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    rcases Nat.even_or_odd n with ⟨j,hj⟩ | ⟨j,hj⟩
    · apply ih j (by omega) (by omega)
      funext i
      have e := congrFun h (2*i+1)
      change word (n+(2*i+1)) = word (2*i+1) at e
      rw [show n+(2*i+1) = 2*(j+i)+1 by omega, odd_bit, odd_bit] at e
      simpa [shift] using e
    · have e := congrFun h 1
      change word (n+1) = word 1 at e
      rw [show n+1=2*(j+1) by omega, even_bit, bit_one] at e
      contradiction

private def orb (x : Seq) : Set Seq := Set.range (fun n => shift n x)
private def hull := closure (orb word)
private abbrev X := ↥hull

private lemma shift_mem {x : Seq} (hx : x ∈ hull) (n : ℕ) : shift n x ∈ hull := by
  apply (show closure (orb word) ⊆ (shift n) ⁻¹' hull from
    closure_minimal ?_ (isClosed_closure.preimage (shift_cont n))) hx
  rintro _ ⟨m,rfl⟩
  exact subset_closure ⟨m+n,(shift_add n m word).symm⟩
private def step (z : X) : X := ⟨shift 1 z.val, shift_mem z.property 1⟩
private def base : X := ⟨word, subset_closure ⟨0,shift_zero word⟩⟩
private instance : CompactSpace X := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
private lemma continuous_step : Continuous step :=
  ((shift_cont 1).comp continuous_subtype_val).subtype_mk _
private lemma iter (n : ℕ) (z : X) : (step^[n] z).val = shift n z.val := by
  induction n with
  | zero => exact (shift_zero _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', show (step (step^[k] z)).val = shift 1 (step^[k] z).val from rfl,
      ih, shift_add]

private lemma prefix_near {z : Seq} (hz : z ∈ hull) (m : ℕ) :
    ∃ n, shift n word ∈ PiNat.cylinder z m := by
  obtain ⟨_,h,⟨n,rfl⟩⟩ := mem_closure_iff.1 hz _ (PiNat.isOpen_cylinder _ _ _) (PiNat.self_mem_cylinder _ _)
  exact ⟨n,h⟩

/-- Every point of the shift hull sees the seed's length-m prefix within 2^m shifts. -/
private lemma seed_prefix (z : X) (m : ℕ) : ∃ t, shift t z.val ∈ PiNat.cylinder word m := by
  let P := 2^m
  obtain ⟨s,hs⟩ := prefix_near z.property (P+m)
  let t := P-s%P
  have hP : 0 < P := by dsimp [P]; positivity
  have ht : t ≤ P := Nat.sub_le _ _
  have hst : s+t=P*(s/P+1) := by
    have := Nat.mod_add_div s P
    have := Nat.mod_lt s hP
    dsimp [t]; rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨t, fun i hi => ?_⟩
  have eqn := PiNat.mem_cylinder_iff.mp hs (t+i) (by omega)
  change word (s+(t+i)) = z.val (t+i) at eqn
  change z.val (t+i) = word i
  rw [← eqn, ← Nat.add_assoc,hst]
  exact repeat_prefix _ _ _ hi

private lemma minimal_orbit (z : X) : Dense (range fun n => step^[n] z) := by
  have hs : word ∈ closure (orb z.val) := by
    apply mem_closure_iff.mpr
    intro U hU hw
    obtain ⟨V,⟨a,m,rfl⟩,ha,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hw hU
    obtain ⟨t,ht⟩ := seed_prefix z m
    rw [PiNat.mem_cylinder_iff_eq.mp ha] at ht
    exact ⟨_, hsub ht, ⟨t,rfl⟩⟩
  have hincl : hull ⊆ closure (orb z.val) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨n,rfl⟩
    apply (show closure (orb z.val) ⊆ (shift n) ⁻¹' closure (orb z.val) from
      closure_minimal ?_ (isClosed_closure.preimage (shift_cont n))) hs
    rintro _ ⟨m,rfl⟩
    exact subset_closure ⟨m+n,(shift_add n m z.val).symm⟩
  intro y
  apply closure_subtype.mpr
  apply closure_mono _ (hincl y.property)
  rintro _ ⟨n,rfl⟩
  exact ⟨_, ⟨n,rfl⟩, iter n z⟩

private lemma aperiodic (z : X) (p : ℕ) (hp : 0 < p) : step^[p] z ≠ z := by
  intro per
  have hc : IsClosed {v : X | step^[p] v = v} :=
    isClosed_eq (continuous_step.iterate p) continuous_id
  have hbase := (show closure (range (fun n => step^[n] z)) ⊆ {v : X | step^[p] v = v} from
    closure_minimal ?_ hc) (minimal_orbit z base)
  · have e := congrArg Subtype.val (show step^[p] base = base from hbase)
    rw [iter] at e
    exact word_no_period p hp e
  · rintro _ ⟨n,rfl⟩
    change step^[p] (step^[n] z) = step^[n] z
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,per]

private lemma positive_expansive : OMA.S_mo_496436.expansive step := by
  left
  refine ⟨1/2, by norm_num, ?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  refine ⟨i,lt_of_not_ge fun h => hi ?_⟩
  have hc : (step^[i] x).val ∈ PiNat.cylinder (step^[i] y).val 1 := by
    apply PiNat.mem_cylinder_iff_dist_le.mpr
    rw [pow_one]
    exact h
  have eq0 := PiNat.mem_cylinder_iff.mp hc 0 (by decide)
  simpa [iter,shift] using eq0

/-- Substitution intertwines the shift with its square at the seed. -/
private lemma doubled (n : ℕ → ℕ)
    (h : Tendsto (fun k => step^[n k] base) atTop (𝓝 base)) :
    Tendsto (fun k => step^[2*n k] base) atTop (𝓝 base) := by
  have h' := tendsto_subtype_rng.mp h
  simp only [iter] at h'
  apply tendsto_subtype_rng.mpr
  simp only [iter]
  change Tendsto (fun k => shift (2*n k) word) atTop (𝓝 word)
  change Tendsto (fun k => shift (n k) word) atTop (𝓝 word) at h'
  apply tendsto_pi_nhds.mpr
  intro i
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
  · have he (k) : shift (2*n k) word i = false := by
      change word (2*n k+i) = false
      rw [show 2*n k+i=2*(n k+j) by omega,even_bit]
    change Tendsto (fun k => shift (2*n k) word i) atTop (𝓝 (word i))
    simp_rw [he]
    rw [show word i = false by rw [show i=2*j by omega,even_bit]]
    exact tendsto_const_nhds
  · have he (k) : shift (2*n k) word i = !(shift (n k) word j) := by
      change word (2*n k+i) = !(word (n k+j))
      rw [show 2*n k+i=2*(n k+j)+1 by omega,odd_bit]
    change Tendsto (fun k => shift (2*n k) word i) atTop (𝓝 (word i))
    simp_rw [he]
    rw [show word i = !(word j) by rw [show i=2*j+1 by omega,odd_bit]]
    exact (continuous_of_discreteTopology (f := Bool.not)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h' j)

end OMA.PeriodDoubling

open OMA.PeriodDoubling Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  let : MetricSpace Seq := PiNat.metricSpace (E := fun _ => Bool)
  intro h
  obtain ⟨y,hy,n,_,h1,h2⟩ := h X step continuous_step minimal_orbit aperiodic positive_expansive base
  exact hy (tendsto_nhds_unique h2 (doubled n h1))
