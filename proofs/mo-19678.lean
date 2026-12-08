import OMAStatements.S_mo_19678

namespace ZetaAux

open OMA.S_mo_19678

/-- The ring of eventually constant integer sequences. -/
def EC : Subring (ℕ → ℤ) where
  carrier := {f | ∃ N : ℕ, ∃ c : ℤ, ∀ n, N ≤ n → f n = c}
  mul_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    exact ⟨max N M, c * d, fun n hn => by
      simp [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn)]⟩
  one_mem' := ⟨0, 1, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    exact ⟨max N M, c + d, fun n hn => by
      simp [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn)]⟩
  zero_mem' := ⟨0, 0, fun _ _ => rfl⟩
  neg_mem' := by
    rintro f ⟨N, c, hf⟩
    exact ⟨N, -c, fun n hn => by simp [hf n hn]⟩

def single (n : ℕ) (c : ℤ) : EC :=
  ⟨Pi.single n c, n + 1, 0, fun m hm => by
    have : m ≠ n := by omega
    simp [this]⟩

lemma single_apply_self (n : ℕ) (c : ℤ) : (single n c).1 n = c := by
  simp [single]

lemma single_mul_single_ne {m n : ℕ} (h : m ≠ n) (a b : ℤ) : single m a * single n b = 0 := by
  apply Subtype.ext
  funext k
  by_cases hk : k = m
  · subst hk
    simp [single, h.symm]
  · simp [single, hk]

lemma single_mul_self (n : ℕ) (a b : ℤ) : single n a * single n b = single n (a * b) := by
  apply Subtype.ext
  funext k
  by_cases hk : k = n
  · subst hk
    simp [single]
  · simp [single, hk]

def ev (n : ℕ) : EC →+* ℤ := (Pi.evalRingHom (fun _ : ℕ => ℤ) n).comp EC.subtype

lemma ev_apply (n : ℕ) (f : EC) : ev n f = f.1 n := rfl

def pp (n : ℕ) : PrimeSpectrum EC :=
  ⟨RingHom.ker (ev n), RingHom.ker_isPrime _⟩

def II : Ideal EC := Ideal.span (Set.range fun n => single n 1)

lemma e_mem_II (n : ℕ) : single n 1 ∈ II := Ideal.subset_span ⟨n, rfl⟩

lemma exists_e_not_mem {q : PrimeSpectrum EC} (hq : q ∈ U II) : ∃ n, single n 1 ∉ q.asIdeal := by
  have hq' : ¬ II ≤ q.asIdeal := hq
  by_contra hne
  exact hq' (Ideal.span_le.2 (by rintro _ ⟨n, rfl⟩; by_contra hn; exact hne ⟨n, hn⟩))

lemma pp_mem_U (n : ℕ) : pp n ∈ U II := by
  intro hle
  have h1 : single n 1 ∈ (pp n).asIdeal := hle (e_mem_II n)
  have h2 : (single n 1).1 n = 0 := h1
  rw [single_apply_self] at h2
  exact one_ne_zero h2

lemma e_not_mem_pp (n : ℕ) : single n 1 ∉ (pp n).asIdeal := by
  intro h1
  have h2 : (single n 1).1 n = 0 := h1
  rw [single_apply_self] at h2
  exact one_ne_zero h2

open Classical in
noncomputable def sigma (q : PrimeSpectrum EC) : Localization.AtPrime q.asIdeal :=
  if h : ∃ n, single n 1 ∉ q.asIdeal then
    algebraMap EC (Localization.AtPrime q.asIdeal)
      (single (Classical.choose h) ((Classical.choose h : ℕ) : ℤ))
  else 0

lemma sigma_of (q : PrimeSpectrum EC) (n : ℕ) (hn : single n 1 ∉ q.asIdeal) :
    sigma q = algebraMap EC (Localization.AtPrime q.asIdeal) (single n (n : ℤ)) := by
  have h : ∃ m, single m 1 ∉ q.asIdeal := ⟨n, hn⟩
  unfold sigma
  rw [dif_pos h]
  have hm : Classical.choose h = n := by
    by_contra hne
    have hspec := Classical.choose_spec h
    have hmem : single (Classical.choose h) 1 * single n 1 ∈ q.asIdeal := by
      rw [single_mul_single_ne hne]
      exact zero_mem _
    rcases q.isPrime.mem_or_mem hmem with h1 | h1
    · exact hspec h1
    · exact hn h1
  rw [hm]

lemma sigma_regular : IsRegularOn (U II) sigma := by
  intro q hq
  obtain ⟨n, hn⟩ := exists_e_not_mem hq
  refine ⟨{q' | single n 1 ∉ q'.asIdeal}, (PrimeSpectrum.basicOpen (single n 1)).isOpen, hn, ?_,
    single n (n : ℤ), single n 1, ?_⟩
  · intro q' hq' hle
    exact hq' (hle (e_mem_II n))
  · intro q' hq'
    refine ⟨hq', ?_⟩
    rw [sigma_of q' n hq', ← map_mul, single_mul_self, one_mul]

lemma key (s a : EC) (hs : s ∈ invertibleOn II)
    (ha : ∀ p ∈ U II, algebraMap EC (Localization.AtPrime p.asIdeal) s * sigma p =
      algebraMap EC (Localization.AtPrime p.asIdeal) a) (n : ℕ) :
    s.1 n * (n : ℤ) = a.1 n ∧ s.1 n ≠ 0 := by
  have hsn : s ∉ (pp n).asIdeal := hs (pp n) (pp_mem_U n)
  have hsn' : s.1 n ≠ 0 := fun h0 => hsn h0
  refine ⟨?_, hsn'⟩
  have h1 := ha (pp n) (pp_mem_U n)
  rw [sigma_of _ n (e_not_mem_pp n), ← map_mul] at h1
  obtain ⟨⟨t, ht⟩, hteq⟩ :=
    (IsLocalization.eq_iff_exists (pp n).asIdeal.primeCompl
      (Localization.AtPrime (pp n).asIdeal)).1 h1
  have htn : t.1 n ≠ 0 := fun h0 => ht h0
  have h2 := congrArg (fun f : EC => f.1 n) hteq
  simp only [Subring.coe_mul, Pi.mul_apply, single_apply_self] at h2
  have h3 : t.1 n * (s.1 n * (n : ℤ)) = t.1 n * a.1 n := by
    simpa [single_apply_self] using h2
  exact mul_left_cancel₀ htn h3

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_19678.main := by
  intro h
  obtain ⟨a, s, hs, ha⟩ := h ZetaAux.EC ZetaAux.II ZetaAux.sigma ZetaAux.sigma_regular
  obtain ⟨N, c, hc⟩ := s.2
  obtain ⟨M, d, hd⟩ := a.2
  have hK1 := ZetaAux.key s a hs ha (max N M)
  have hK2 := ZetaAux.key s a hs ha (max N M + 1)
  have e1 : s.1 (max N M) = c := hc _ (le_max_left _ _)
  have e2 : s.1 (max N M + 1) = c := hc _ (le_trans (le_max_left _ _) (Nat.le_succ _))
  have f1 : a.1 (max N M) = d := hd _ (le_max_right _ _)
  have f2 : a.1 (max N M + 1) = d := hd _ (le_trans (le_max_right _ _) (Nat.le_succ _))
  have g1 := hK1.1
  have g2 := hK2.1
  rw [e1, f1] at g1
  rw [e2, f2] at g2
  rw [Nat.cast_succ, mul_add, mul_one] at g2
  have hc0 : c = 0 := by linarith
  exact hK1.2 (by rw [e1]; exact hc0)
