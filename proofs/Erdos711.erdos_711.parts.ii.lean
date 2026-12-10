import FormalConjectures.ErdosProblems.«711»
import Mathlib

namespace Erdos711

lemma halve {n L : ℕ} (h : HasDivisibleDistinctTuple n (4 * n) L) :
    HasDivisibleDistinctTuple n n (n + (L + 1) / 2) := by
  obtain ⟨c, hc, hb⟩ := h
  have key (j : Fin n) (h : 2 * j.1 + 1 < n) :
      ∃ v, c ⟨_, h⟩ = 2 * v ∧ 2 * n < v ∧ n < v ∧ v < n + (n + (L + 1) / 2) ∧ (j.1 + 1) ∣ v := by
    obtain ⟨h1, h2, t, ht⟩ := hb ⟨_, h⟩
    have : c ⟨_, h⟩ = 2 * ((j.1 + 1) * t) := by rw [ht]; dsimp only; ring
    exact ⟨_, this, by omega, by omega, by omega, Dvd.intro _ rfl⟩
  choose v hv using key
  refine ⟨fun j => if h : 2 * j.1 + 1 < n then v j h else 2 * (j.1 + 1), fun j j' e => ?_, fun j => ?_⟩
  · dsimp only at e; split_ifs at e with h h' h'
    · have := hv j h; have := hv j' h'
      have := Fin.mk.inj (hc (show c ⟨_, h⟩ = c ⟨_, h'⟩ by omega)); omega
    · have := hv j h; omega
    · have := hv j' h'; omega
    · omega
  · dsimp only; split_ifs with h
    · exact (hv j h).2.2
    · have := hb j; exact ⟨by omega, by omega, Dvd.intro_left _ rfl⟩

lemma scale {n₀ n L : ℕ} (e : ℕ) (h : e * n₀ + n₀ ≤ n ∧ n < e * n₀ + 2 * n₀ ∧ L + 3 * n₀ ≤ 2 * n + e + 1)
    (h' : HasDivisibleDistinctTuple n n L) : HasDivisibleDistinctTuple n₀ n₀ (2 * n₀ + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, ha, hb⟩ := h'
  have hidx (j : Fin n₀) : e * (j.1 + 1) + j < n := by have : e * (j.1 + 1) ≤ e * n₀ := Nat.mul_le_mul_left e j.2; omega
  have key (j : Fin n₀) : ∃ u, a ⟨_, hidx j⟩ = (e + 1) * u ∧ n₀ < u ∧ u < n₀ + (2 * n₀ + 1) ∧ (j.1 + 1) ∣ u := by
    obtain ⟨h4, h5, t, ht⟩ := hb ⟨_, hidx j⟩
    dsimp only at ht
    refine ⟨(j.1 + 1) * t, by rw [ht]; ring, ?_, ?_, Dvd.intro _ rfl⟩ <;> nlinarith
  choose u hu using key
  refine ⟨u, fun j j' h => ?_, fun j => (hu j).2⟩
  have := Fin.mk.inj (ha (show a ⟨_, hidx j⟩ = a ⟨_, hidx j'⟩ by rw [(hu j).1, (hu j').1, h]))
  exact Fin.ext (by nlinarith)

def certK : List (Fin 12800) := [
  2267, 2303, 2351, 2429, 2519, 2559, 2591, 2639, 2645, 2672, 2687, 2699, 2743, 2771, 2799, 2834,
  2879, 2915, 2939, 2969, 2999, 3023, 3071, 3079, 3119, 3135, 3149, 3158, 3167, 3199, 3239, 3275,
  3299, 3359, 3374, 3401, 3455, 3499, 3509, 3519, 3527, 3563, 3599, 3639, 3644, 3695, 3743, 3749,
  3779, 3839, 3887, 3899, 3919, 3959, 3968, 3999, 4031, 4049, 4115, 4157, 4159, 4199, 4211, 4223,
  4311, 4319, 4355, 4367, 4399, 4409, 4454, 4479, 4499, 4535, 4607, 4619, 4679, 4703, 4724, 4751,
  4799, 4839, 4859, 4899, 4913, 4927, 4949, 4991, 4999, 5039, 5095, 5119, 5183, 5249, 5264, 5279,
  5291, 5345, 5375, 5399, 5459, 5487, 5543, 5599, 5615, 5624, 5631, 5669, 5759, 5807, 5823, 5831,
  5849, 5879, 5939, 5999, 6047, 6074, 6143, 6159, 6173, 6236, 6239, 6271, 6299, 6317, 6335, 6399,
  6467, 6479, 6533, 6551, 6599, 6614, 6719, 6749, 6803, 6859, 6911, 6929, 6999, 7019, 7039, 7055,
  7127, 7199, 7259, 7279, 7289, 7349, 7370, 7391, 7424, 7487, 7499, 7559, 7643, 7679, 7699, 7775,
  7799, 7839, 7874, 7919, 7937, 7999, 8018, 8063, 8099, 8189, 8231, 8249, 8315, 8319, 8399, 8423,
  8447, 8504, 8623, 8639, 8711, 8735, 8747, 8749, 8774, 8799, 8819, 8909, 8959, 8999, 9071, 9099,
  9215, 9239, 9260, 9359, 9374, 9407, 9449, 9476, 9503, 9599, 9603, 9679, 9701, 9719, 9749, 9799,
  9800, 9827, 9855, 9899, 9983, 9999, 10079, 10124, 10191, 10205, 10239, 10289, 10367, 10394, 10399,
  10499, 10529, 10559, 10583, 10691, 10751, 10779, 10799, 10889, 10919, 10934, 10975, 10999, 11024,
  11087, 11199, 11231, 11249, 11263, 11339, 11465, 11519, 11549, 11615, 11647, 11663, 11699, 11759,
  11879, 11906, 11999, 12095, 12099, 12149, 12249, 12284, 12287, 12319, 12347, 12374, 12473, 12479,
  12499, 12543, 12599, 12635, 12671, 12739, 12799]

def certN : List ℕ :=
  (certK.flatMap fun i => ((List.range (38400 / (i.1 + 1) + 1)).map ((i.1 + 1) * ·)).filter (12800 < ·)).eraseDups

lemma cert : ¬ HasDivisibleDistinctTuple 12800 12800 25601 := fun ⟨a, ha, hb⟩ => by
  have h : certK.Nodup ∧ certN.length < certK.length := by decide +kernel
  have := (h.1.map ha).length_le_of_subset (l₂ := certN) fun _ hy => ?_
  · simp at this; omega
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hlo, hhi, q, hq⟩ := hb x
  exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, hx, List.mem_filter.2 ⟨List.mem_map.2 ⟨q,
    List.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith))), hq.symm⟩,
    decide_eq_true hlo⟩⟩)

end Erdos711

open Erdos711 Filter in
theorem OMA.solution : type_of% @Erdos711.erdos_711.parts.ii := fun B => by
  classical
  have ex (n m : ℕ) : ∃ L, IsMinimalIntervalLength n m L :=
    have h : ∃ L, HasDivisibleDistinctTuple n m L := ⟨(n + 1) * (m + 1), fun i => (i.1 + 1) * (m + 1),
      fun i j h => Fin.ext (by simpa using h), fun i => ⟨by dsimp only; nlinarith, by dsimp only; nlinarith [i.2], Dvd.intro _ rfl⟩⟩
    ⟨_, Nat.find_spec h, fun _ => Nat.find_min' h⟩
  filter_upwards [eventually_ge_atTop (12800 * (38401 + B))] with n hn
  obtain ⟨Lm, hLm⟩ := ex n (4 * n); obtain ⟨Ln, hLn⟩ := ex n n
  have := hLn.2 _ (halve hLm.1)
  exact ⟨4 * n, Lm, Ln, hLm, hLn, not_lt.1 fun h => cert (scale (n / 12800 - 1) (by omega) hLn.1)⟩
