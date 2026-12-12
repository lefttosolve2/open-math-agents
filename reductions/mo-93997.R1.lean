import OMAStatements.S_mo_93997

namespace OMA.R_mo_93997_R1

open OMA.S_mo_93997

private abbrev BoundedWord (k n : ℕ) :=
  Σ m : {i : Fin (n + 1) // i.val ≠ 0}, Fin m.val.val → Fin k

private def boundedWord {k n : ℕ} (w : BoundedWord k n) : List (Fin k) := List.ofFn w.2

private def substitution {k n : ℕ} (u : List ℕ)
    (a : u.toFinset → BoundedWord k n) (x : ℕ) : List (Fin k) :=
  if hx : x ∈ u.toFinset then boundedWord (a ⟨x, hx⟩) else []

private def occursInWord {k n : ℕ} (v : List (Fin k)) (w : Fin n → Fin k) : Prop :=
  ∃ i : Fin (n + 1), if h : i.val + v.length ≤ n then
    ∀ j : Fin v.length, w ⟨i.val + j.val, by omega⟩ = v.get j
  else False

private instance {k n : ℕ} (v : List (Fin k)) (w : Fin n → Fin k) :
    Decidable (occursInWord v w) := by
  unfold occursInWord
  exact Fintype.decidableExistsFintype

private def boundedInstance {k n : ℕ} (u : List ℕ) (w : Fin n → Fin k) : Prop :=
  ∃ a : u.toFinset → BoundedWord k n, occursInWord (u.flatMap (substitution u a)) w

private instance {k n : ℕ} (u : List ℕ) (w : Fin n → Fin k) :
    Decidable (boundedInstance u w) := by
  unfold boundedInstance
  infer_instance

/-- Check a finite word by enumerating nonempty images of length at most the word length
for each variable in the pattern. -/
private def avoids {k n : ℕ} (u : List ℕ) (w : Fin n → Fin k) : Bool :=
  decide (¬ boundedInstance u w)

private theorem occursInWord_iff {k n : ℕ} (v : List (Fin k)) (w : Fin n → Fin k) :
    occursInWord v w ↔ ∃ i : ℕ, ∃ h : i + v.length ≤ n,
      ∀ j : Fin v.length, w ⟨i + j.val, by omega⟩ = v.get j := by
  constructor
  · rintro ⟨i, hi⟩
    split at hi
    · exact ⟨i.val, ‹_›, hi⟩
    · exact hi.elim
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, by omega⟩, by simpa only [dif_pos hi] using h⟩

private theorem boundedInstance_iff {k n : ℕ} (u : List ℕ) (w : Fin n → Fin k) :
    boundedInstance u w ↔ ∃ h : ℕ → List (Fin k),
      (∀ x ∈ u, h x ≠ []) ∧ occursInWord (u.flatMap h) w := by
  constructor
  · rintro ⟨a, hmatch⟩
    refine ⟨substitution u a, ?_, hmatch⟩
    intro x hx
    have hmem : x ∈ u.toFinset := List.mem_toFinset.mpr hx
    have hlen : (substitution u a x).length = (a ⟨x, hmem⟩).1.val.val := by
      simp [substitution, hmem, boundedWord]
    exact fun he => (a ⟨x, hmem⟩).1.property (hlen.symm.trans (congrArg List.length he))
  · rintro ⟨h, hnonempty, hmatch⟩
    obtain ⟨i, hi, _⟩ := (occursInWord_iff _ _).mp hmatch
    have hlen (x : ℕ) (hx : x ∈ u) : (h x).length ≤ n := by
      have hinfix : h x <:+: u.flatMap h := List.infix_of_mem_flatten (List.mem_map_of_mem hx)
      exact hinfix.length_le.trans (by omega)
    let a : u.toFinset → BoundedWord k n := fun x =>
      ⟨⟨⟨(h x).length, Nat.lt_succ_of_le (hlen x (List.mem_toFinset.mp x.property))⟩,
        fun hz => hnonempty x (List.mem_toFinset.mp x.property) (List.length_eq_zero_iff.mp hz)⟩,
        (h x).get⟩
    have hword (x : ℕ) (hx : x ∈ u) : substitution u a x = h x := by
      rw [substitution, dif_pos (List.mem_toFinset.mpr hx)]
      exact List.ofFn_get _
    exact ⟨a, by rwa [List.flatMap_congr hword]⟩

private theorem shorter_avoids {k n m : ℕ} (u : List ℕ) (hm : m ≤ n) (w : Fin n → Fin k)
    (hw : avoids u w = true) : avoids u (fun i : Fin m => w (Fin.castLE hm i)) = true := by
  simp only [avoids, decide_eq_true_eq, boundedInstance_iff] at hw ⊢
  rintro ⟨h, hn, hh⟩
  obtain ⟨i, hi, he⟩ := (occursInWord_iff _ _).mp hh
  apply hw
  exact ⟨h, hn, (occursInWord_iff _ _).mpr ⟨i, hi.trans hm, he⟩⟩

private theorem prefixes_avoid {k : ℕ} (u : List ℕ) (w : ℕ → Fin k)
    (hw : ∀ h : ℕ → List (Fin k), (∀ x ∈ u, h x ≠ []) → ¬ IsFactor (u.flatMap h) w)
    (n : ℕ) : avoids u (fun i : Fin n => w i.val) = true := by
  simp only [avoids, decide_eq_true_eq, boundedInstance_iff]
  rintro ⟨h, hn, hh⟩
  obtain ⟨i, _, he⟩ := (occursInWord_iff _ _).mp hh
  exact hw h hn ⟨i, he⟩

private theorem avoid_of_prefixes {k : ℕ} (u : List ℕ) (w : ℕ → Fin k)
    (hw : ∀ n, avoids u (fun i : Fin n => w i.val) = true) : Avoidable u k := by
  refine ⟨w, ?_⟩
  rintro h hn ⟨i, hi⟩
  have hp := hw (i + (u.flatMap h).length)
  simp only [avoids, decide_eq_true_eq, boundedInstance_iff] at hp
  exact hp ⟨h, hn, (occursInWord_iff _ _).mpr ⟨i, le_rfl, hi⟩⟩

/-- Find a pattern with a passing six-letter test at every length and a single length at which
all five-letter words fail. For each given length both tests use finite Boolean search. -/
def H1 : Prop :=
  ∃ u : List ℕ, (∀ n, ∃ w : Fin n → Fin 6, avoids u w = true) ∧
    ∃ n, ∀ w : Fin n → Fin 5, avoids u w = false

/-- The finite-alphabet form of König's lemma for a prefix-closed family of six-letter words. -/
def H2 : Prop :=
  ∀ C : (n : ℕ) → (Fin n → Fin 6) → Prop,
    (∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i))) →
    (∀ n, ∃ w, C n w) → ∃ w : ℕ → Fin 6, ∀ n, C n (fun i => w i.val)

theorem main : H1 → H2 → type_of% @OMA.S_mo_93997.main := by
  rintro ⟨u, hsix, n, hfive⟩ hcompact
  obtain ⟨w, hw⟩ := hcompact (fun _ v => avoids u v = true)
    (fun _ _ hm v hv => shorter_avoids u hm v hv) hsix
  refine ⟨u, avoid_of_prefixes u w hw, ?_⟩
  rintro ⟨v, hv⟩
  have h := prefixes_avoid u v hv n
  rw [hfive] at h
  contradiction

end OMA.R_mo_93997_R1
