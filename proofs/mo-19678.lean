import OMAStatements.S_mo_19678

namespace OMA_Helpers

open OMA.S_mo_19678

private def sequenceRing : Subring ((ℕ × Bool) → ℤ) where
  carrier := {f | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n, false) = f (n, true)}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change f (n, false) + g (n, false) = f (n, true) + g (n, true)
    rw [hf n ((le_max_left N M).trans hn), hg n ((le_max_right N M).trans hn)]
  mul_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change f (n, false) * g (n, false) = f (n, true) * g (n, true)
    rw [hf n ((le_max_left N M).trans hn), hg n ((le_max_right N M).trans hn)]
  neg_mem' := by
    rintro f ⟨N, hf⟩
    exact ⟨N, fun n hn => congrArg Neg.neg (hf n hn)⟩

private def spike (i : ℕ × Bool) : sequenceRing :=
  ⟨fun j => if j = i then 1 else 0, by
    refine ⟨i.1 + 1, fun n hn => ?_⟩
    have hne (b : Bool) : (n, b) ≠ i := by
      intro h
      have he := congrArg Prod.fst h
      change n = i.1 at he
      omega
    simp [hne]⟩

private theorem spike_mul {i j : ℕ × Bool} (h : i ≠ j) :
    spike i * spike j = 0 := by
  apply Subtype.ext
  funext k
  change (if k = i then (1 : ℤ) else 0) * (if k = j then 1 else 0) = 0
  by_cases hk : k = i
  · subst k
    simp [h]
  · simp [hk]

private def spikeIdeal : Ideal sequenceRing := Ideal.span (Set.range spike)

private theorem mem_open_iff {p : PrimeSpectrum sequenceRing} :
    p ∈ U spikeIdeal ↔ ∃ i, spike i ∉ p.asIdeal := by
  classical
  constructor
  · intro hp
    by_contra! h
    apply hp
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  · rintro ⟨i, hi⟩ hp
    exact hi (hp (Ideal.subset_span (Set.mem_range_self i)))

private noncomputable def sectionValue (p : PrimeSpectrum sequenceRing) :
    Localization.AtPrime p.asIdeal := by
  classical
  exact if ∃ n : ℕ, spike (n, true) ∉ p.asIdeal then 1 else 0

private theorem sectionValue_eq {p : PrimeSpectrum sequenceRing} {i : ℕ × Bool}
    (hi : spike i ∉ p.asIdeal) :
    sectionValue p = if i.2 then 1 else 0 := by
  rcases i with ⟨n, b⟩
  cases b
  · have h : ¬ ∃ m : ℕ, spike (m, true) ∉ p.asIdeal := by
      rintro ⟨m, hm⟩
      have hne : (n, false) ≠ (m, true) := by simp
      exact (p.isPrime.mem_or_mem_of_mul_eq_zero (spike_mul hne)).elim hi hm
    simp [sectionValue, h]
  · have h : ∃ m : ℕ, spike (m, true) ∉ p.asIdeal := ⟨n, hi⟩
    simp [sectionValue, h]

private theorem sectionValue_regular : IsRegularOn (U spikeIdeal) sectionValue := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_open_iff.mp hp
  refine ⟨PrimeSpectrum.basicOpen (spike i), PrimeSpectrum.isOpen_basicOpen,
    hi, ?_, (if i.2 then 1 else 0), 1, ?_⟩
  · intro q hq
    exact mem_open_iff.mpr ⟨i, hq⟩
  · intro q hq
    refine ⟨q.isPrime.one_notMem, ?_⟩
    rw [map_one, one_mul, sectionValue_eq ((PrimeSpectrum.mem_basicOpen _ _).mp hq)]
    cases i.2 <;> simp

private def coord (i : ℕ × Bool) : sequenceRing →+* ℤ where
  toFun f := f.val i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def point (i : ℕ × Bool) : PrimeSpectrum sequenceRing :=
  ⟨RingHom.ker (coord i), RingHom.ker_isPrime (coord i)⟩

private theorem point_spike (i : ℕ × Bool) : spike i ∉ (point i).asIdeal := by
  intro h
  have he := (RingHom.mem_ker (f := coord i)).mp h
  change (if i = i then (1 : ℤ) else 0) = 0 at he
  simp at he

private theorem point_mem (i : ℕ × Bool) : point i ∈ U spikeIdeal :=
  mem_open_iff.mpr ⟨i, point_spike i⟩

private theorem coord_eq {i : ℕ × Bool} {x y : sequenceRing}
    (h : algebraMap sequenceRing (Localization.AtPrime (point i).asIdeal) x =
      algebraMap sequenceRing (Localization.AtPrime (point i).asIdeal) y) :
    coord i x = coord i y := by
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (point i).asIdeal.primeCompl
      (Localization.AtPrime (point i).asIdeal)).mp h
  have hc' : coord i (c : sequenceRing) ≠ 0 := by
    intro hz
    exact c.property ((RingHom.mem_ker (f := coord i)).mpr hz)
  apply mul_left_cancel₀ hc'
  simpa only [map_mul] using congrArg (coord i) hc

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_19678.main := by
  intro h
  obtain ⟨a, s, hs, ha⟩ := h sequenceRing spikeIdeal sectionValue sectionValue_regular
  obtain ⟨N, hN⟩ := a.property
  have hzero : coord (N, false) (0 : sequenceRing) = coord (N, false) a := by
    apply coord_eq
    have he := ha (point (N, false)) (point_mem (N, false))
    have hv : sectionValue (point (N, false)) = 0 :=
      sectionValue_eq (point_spike (N, false))
    rw [hv, mul_zero] at he
    rw [map_zero]
    exact he
  have hsame : coord (N, true) s = coord (N, true) a := by
    apply coord_eq
    have he := ha (point (N, true)) (point_mem (N, true))
    have hv : sectionValue (point (N, true)) = 1 :=
      sectionValue_eq (point_spike (N, true))
    rw [hv, mul_one] at he
    exact he
  have hsne : coord (N, true) s ≠ 0 := fun hz =>
    hs (point (N, true)) (point_mem (N, true)) ((RingHom.mem_ker (f := coord (N, true))).mpr hz)
  exact hsne (calc
    coord (N, true) s = coord (N, true) a := hsame
    _ = coord (N, false) a := (hN N le_rfl).symm
    _ = 0 := hzero.symm.trans (map_zero _))
