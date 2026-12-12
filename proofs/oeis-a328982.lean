import OMAStatements.S_oeis_a328982

-- Problem: oeis-a328982 (statement written in this run, statements/oeis-a328982.lean)
-- Credit: @julianibarz

namespace A328982
open OMA.S_oeis_a328982

def e (m : ℕ) : ℕ := m.factorization 2 % 2
lemma eb (m : ℕ) : e m < 2 := Nat.mod_lt _ (by omega)
lemma e0 : e 0 = 0 := by simp [e]
lemma eo (m : ℕ) : e (2*m+1) = 0 := by
  simp [e, Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 2*m+1 by omega)]
lemma ed (m : ℕ) (hm : 0 < m) : e (2*m) + e m = 1 := by
  have : (2*m).factorization 2 = 1 + m.factorization 2 := by
    rw [Nat.factorization_mul (by omega) (by omega)]; simp [Nat.prime_two.factorization]
  unfold e; rw [this]; omega

def seq (i : ℕ) : ℕ :=
  let m := i / 4
  match i % 4 with
  | 0 => 10*m+1+e m
  | 1 => 5*m+3
  | 2 => 10*m+7
  | _ => 5*(m+1)

lemma s0 (m : ℕ) : seq (4*m) = 10*m+1+e m := by simp [seq, show 4*m/4 = m by omega]
lemma s1 (m : ℕ) : seq (4*m+1) = 5*m+3 := by simp [seq, show (4*m+1)/4 = m by omega, show (4*m+1)%4 = 1 by omega]
lemma s2 (m : ℕ) : seq (4*m+2) = 10*m+7 := by simp [seq, show (4*m+2)/4 = m by omega, show (4*m+2)%4 = 2 by omega]
lemma s3 (m : ℕ) : seq (4*m+3) = 5*(m+1) := by simp [seq, show (4*m+3)/4 = m by omega, show (4*m+3)%4 = 3 by omega]
lemma s00 : seq 0 = 1 := by simpa [e0] using s0 0
lemma d00 : difference seq 0 = 2 := by
  change (seq 1 : ℤ) - seq 0 = 2; rw [s1 0, s00]; decide
lemma d0 (m : ℕ) : difference seq (4*(m+1)) = -((5:ℤ)*(m+1)-2+e (m+1)) := by simp only [difference, s0, s1]; omega
lemma d1 (m : ℕ) : difference seq (4*m+1) = (5:ℤ)*m+4 := by
  simp only [difference, show 4*m+1+1 = 4*m+2 by omega, s1, s2]; omega
lemma d2 (m : ℕ) : difference seq (4*m+2) = -((5:ℤ)*m+2) := by
  simp only [difference, show 4*m+2+1 = 4*m+3 by omega, s2, s3]; omega
lemma d3 (m : ℕ) : difference seq (4*m+3) = (5:ℤ)*(m+1)+1+e (m+1) := by
  simp only [difference, show 4*m+3+1 = 4*(m+1) by omega, s3, s0]; omega

lemma idx (i : ℕ) : ∃ m, i = 4*m ∨ i = 4*m+1 ∨ i = 4*m+2 ∨ i = 4*m+3 := ⟨i/4, by omega⟩
lemma didx (i : ℕ) : i = 0 ∨ ∃ m, i = 4*(m+1) ∨ i = 4*m+1 ∨ i = 4*m+2 ∨ i = 4*m+3 := by
  rcases i with _ | j; exact Or.inl rfl; exact Or.inr ⟨j/4, by omega⟩

lemma seq_adm : admissible seq := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · obtain ⟨m, rfl|rfl|rfl|rfl⟩ := idx i <;> simp only [s0, s1, s2, s3] <;> omega
  · obtain ⟨m, rfl|rfl|rfl|rfl⟩ := idx i <;> obtain ⟨n, rfl|rfl|rfl|rfl⟩ := idx j <;>
      simp only [s0, s1, s2, s3] at h <;> have := eb m <;> have := eb n <;> omega
  · rcases didx i with rfl | ⟨m, rfl|rfl|rfl|rfl⟩ <;>
      rcases didx j with rfl | ⟨n, rfl|rfl|rfl|rfl⟩ <;>
      simp only [d00, d0, d1, d2, d3] at h <;> try have := eb (m+1)
    all_goals try have := eb (n+1)
    all_goals omega
  · obtain ⟨m, rfl|rfl|rfl|rfl⟩ := idx i <;>
      rcases didx j with rfl | ⟨n, rfl|rfl|rfl|rfl⟩ <;>
      simp only [s0, s1, s2, s3, d00, d0, d1, d2, d3] at h <;> have := eb m
    all_goals try have := eb (n+1)
    all_goals try omega
    · have hm : m = 0 := by omega
      rw [hm, e0] at h; omega
    · have hq : n+1 = 2*m := by omega
      rw [hq] at h; have := ed m (by omega); omega
    · have hq : n+1 = 2*m+1 := by omega
      rw [hq, eo] at h; omega

lemma neg_terms (k : ℕ) : occursInA328982 k ↔ ∃ i, difference seq i = -(k : ℤ) := by
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨4*m+2, by rw [d2]; omega⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
      exact ⟨4*(n+1), by rw [d0]; change _ = -(↑(5*(n+1)-2+e (n+1)) : ℤ); omega⟩
  · rintro ⟨i, hi⟩
    rcases didx i with rfl | ⟨m, rfl|rfl|rfl|rfl⟩ <;> simp only [d00, d0, d1, d2, d3] at hi
    · omega
    · exact Or.inr ⟨m+1, by omega, by change k = 5*(m+1)-2+e (m+1); omega⟩
    · omega
    · exact Or.inl ⟨m, by omega⟩
    · omega

def occ (i x : ℕ) : Prop :=
  (∃ j ≤ i, seq j = x) ∨ (∃ j < i, difference seq j = (x : ℤ))

lemma eh (q i : ℕ) (hq : 0 < q) (hi : 4*q-1 ≤ i) : occ i (5*q+2-e q) := by
  obtain ⟨m, rfl|rfl⟩ : ∃ m, q = 2*m ∨ q = 2*m+1 := ⟨q/2, by omega⟩
  · have := ed m (by omega); exact Or.inl ⟨4*m, by omega, by rw [s0]; omega⟩
  · have := eo m; exact Or.inl ⟨4*m+2, by omega, by rw [s2, this]; omega⟩

lemma occ_of (i x : ℕ) (hx : 0 < x)
    (h : 4*(x/5) + (if x%5 = 0 then 0 else if x = 2 then 2 else if x%5 ≤ 2 then 1 else x%5-1) ≤ i+1) :
    occ i x := by
  set q := x/5; set r := x%5; have := eb q
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with hr|hr|hr|hr|hr
  · simp [hr] at h
    obtain ⟨m, hq⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
    exact Or.inl ⟨4*m+3, by omega, by rw [s3]; omega⟩
  · have hx2 : x ≠ 2 := by omega
    simp [hr, hx2] at h
    by_cases hq : q = 0
    · exact Or.inl ⟨0, by omega, by rw [s00]; omega⟩
    · by_cases he : x = 5*q+2-e q
      · rw [he]; exact eh q i (by omega) (by omega)
      · obtain ⟨m, hq'⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
        exact Or.inr ⟨4*m+3, by omega, by rw [d3, ← hq']; omega⟩
  · by_cases hx2 : x = 2
    · simp [hr, hx2] at h; exact Or.inr ⟨0, by omega, by rw [d00]; omega⟩
    · simp [hr, hx2] at h
      by_cases he : x = 5*q+2-e q
      · rw [he]; exact eh q i (by omega) (by omega)
      · obtain ⟨m, hq'⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
        exact Or.inr ⟨4*m+3, by omega, by rw [d3, ← hq']; omega⟩
  · have hx2 : x ≠ 2 := by omega
    simp [hr, hx2] at h; exact Or.inl ⟨4*q+1, by omega, by rw [s1]; omega⟩
  · have hx2 : x ≠ 2 := by omega
    simp [hr, hx2] at h; exact Or.inr ⟨4*q+1, by omega, by rw [d1]; omega⟩

lemma blocked (i x : ℕ) (hx : 0 < x) (hlt : x < seq (i+1)) :
    occ i x ∨ (seq i ≤ x ∧ occ i (x - seq i)) := by
  rcases didx i with rfl | ⟨m, rfl|rfl|rfl|rfl⟩
  · change x < seq 1 at hlt; rw [s1 0] at hlt; rw [s00]
    rcases (show x = 1 ∨ x = 2 by omega) with rfl|rfl
    · exact Or.inl (Or.inl ⟨0, le_rfl, s00⟩)
    · exact Or.inr ⟨by omega, Or.inl ⟨0, le_rfl, s00⟩⟩
  · rw [s1] at hlt; exact Or.inl (occ_of _ _ hx (by split_ifs <;> omega))
  · have : seq (4*m+1+1) = 10*m+7 := by rw [show 4*m+1+1 = 4*m+2 by omega, s2]
    rw [s1]; by_cases h : x ≤ 5*m+3
    · exact Or.inl (occ_of _ _ hx (by split_ifs <;> omega))
    · exact Or.inr ⟨by omega, occ_of _ _ (by omega) (by split_ifs <;> omega)⟩
  · have : seq (4*m+2+1) = 5*(m+1) := by rw [show 4*m+2+1 = 4*m+3 by omega, s3]
    exact Or.inl (occ_of _ _ hx (by split_ifs <;> omega))
  · have : seq (4*m+3+1) = 10*(m+1)+1+e (m+1) := by rw [show 4*m+3+1 = 4*(m+1) by omega, s0]
    rw [s3]; by_cases h : x ≤ 5*(m+1)
    · exact Or.inl (occ_of _ _ hx (by split_ifs <;> omega))
    · refine Or.inr ⟨by omega, ?_⟩
      by_cases hd : x - 5*(m+1) ≤ 5*(m+1)
      · exact occ_of _ _ (by omega) (by split_ifs <;> omega)
      · have := eb (m+1); rw [show x - 5*(m+1) = 5*(m+1)+2-e (m+1) by omega]
        exact eh (m+1) _ (by omega) (by omega)

lemma seq_least (t : ℕ → ℕ) (ht : admissible t) :
    t = seq ∨ Pi.Lex (· < ·) (· < ·) seq t := by
  classical
  by_cases h : t = seq; · exact Or.inl h
  have hex : ∃ i, t i ≠ seq i := by by_contra hn; exact h (funext fun i => not_not.mp fun hi => hn ⟨i, hi⟩)
  have hne : t (Nat.find hex) ≠ seq (Nat.find hex) := Nat.find_spec hex
  have hp : ∀ j < Nat.find hex, t j = seq j := fun j hj => not_not.mp (Nat.find_min hex hj)
  generalize Nat.find hex = i at hne hp
  refine Or.inr ⟨i, fun j hj => (hp j hj).symm, lt_of_le_of_ne ?_ hne.symm⟩
  cases i with
  | zero => rw [s00]; exact ht.1 0
  | succ i =>
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨hpos, hinj, hdiff, hdisj⟩ := ht
    have hpd : ∀ j < i, difference t j = difference seq j := fun j hj => by
      simp only [difference, hp j (by omega), hp (j+1) (by omega)]
    rcases blocked i (t (i+1)) (hpos _) hlt with (⟨j, hj, hv⟩ | ⟨j, hj, hv⟩) | ⟨hle, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩
    · have := hinj ((hp j (by omega)).trans hv); omega
    · exact hdisj (i+1) j ((hpd j hj).trans hv).symm
    · exact hdisj j i (by simp only [difference, hp j (by omega), hp i (by omega)]; omega)
    · have hd : difference t i = ((t (i+1) - seq i : ℕ) : ℤ) := by simp only [difference, hp i (by omega)]; omega
      have := hdiff ((hpd j hj).trans (hv.trans hd.symm)); omega

end A328982

theorem OMA.solution : type_of% @OMA.S_oeis_a328982.main :=
  ⟨A328982.seq, A328982.seq_adm, A328982.seq_least, A328982.neg_terms⟩
