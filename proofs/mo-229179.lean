import OMAStatements.S_mo_229179
import Mathlib.Algebra.Colimit.Module

open OMA.S_mo_229179

theorem OMA.solution : type_of% @OMA.S_mo_229179.main := by
  intro R _
  have extnz {M : Type} [AddCommGroup M] [Module R M] {x : M} (hx : x ∈ smulSubmodule (jacobsonRadical R) M) :
      ∀ p : R, p • x ≠ 0 → ∃ t : R × M, t.1 ∈ jacobsonRadical R ∧ (p * t.1) • t.2 ≠ 0 := by
    unfold smulSubmodule at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨r, hr, y, rfl⟩ := hx; exact fun p hp => ⟨(r, y), hr, by simpa only [mul_smul] using hp⟩
    | zero => exact fun p hp => (hp (smul_zero p)).elim
    | add x y _ _ ihx ihy =>
      intro p hp
      by_cases h : p • x = 0
      · exact ihy p (by simpa only [smul_add, h, zero_add] using hp)
      · exact ihx p h
    | smul c x _ ih =>
      intro p hp
      obtain ⟨⟨r, y⟩, hr, hn⟩ := ih (p * c) (by simpa only [mul_smul] using hp)
      exact ⟨(c * r, y), fun s => by simpa only [mul_assoc] using hr (s * c), by simpa only [mul_assoc] using hn⟩
  let tr (a : ℕ → R) (i j : ℕ) (hij : i ≤ j) : R →ₗ[R] R :=
    Nat.leRecOn (C := fun _ => R →ₗ[R] R) hij (fun {k} f => (LinearMap.mulRight R (a k)).comp f) LinearMap.id
  have ts (a : ℕ → R) (i : ℕ) (r : R) : tr a i i le_rfl r = r := by simp only [tr, Nat.leRecOn_self, LinearMap.id_apply]
  have tk (a : ℕ → R) {i j : ℕ} (hij : i ≤ j) (r : R) : tr a i (j + 1) (Nat.le_succ_of_le hij) r = tr a i j hij r * a j := by
    simp only [tr, Nat.leRecOn_succ hij, LinearMap.comp_apply, LinearMap.mulRight_apply]
  refine ⟨fun hT M _ _ hM => ?_, fun h a ha => ?_⟩
  · have van (x : M) : x = 0 := by_contra fun hx => by
      let S := {s : R × M // s.1 • s.2 ≠ 0}
      let st (s : S) := Classical.indefiniteDescription _ (extnz (x := s.1.2) (by rw [hM]; exact Submodule.mem_top) s.1.1 s.2)
      let states : ℕ → S := Nat.rec ⟨(1, x), by simpa only [one_smul] using hx⟩ fun _ s => ⟨(s.1.1 * (st s).1.1, (st s).1.2), (st s).2.2⟩
      let a (n : ℕ) : R := (st (states n)).1.1
      have peq (n : ℕ) : seqProd a n = (states n).1.1 := by
        induction n with | zero => rfl | succ n ih => change seqProd a n * a n = (states n).1.1 * a n; rw [ih]
      obtain ⟨n, hn⟩ := hT a fun n => (st (states n)).2.1
      exact (states n).2 (by rw [← peq n, hn, zero_smul])
    exact ⟨fun x y => (van x).trans (van y).symm⟩
  · let _ : DirectedSystem (fun _ : ℕ => R) (tr a · · ·) := ⟨fun {i} => ts a i, fun {k j i} hij hjk r => by
      induction k, hjk using Nat.le_induction with
      | base => rw [ts]
      | succ k hjk ih => rw [tk a hjk, tk a (hij.trans hjk), ih]⟩
    let D := Module.DirectLimit (fun _ : ℕ => R) (tr a)
    let ι := Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (tr a)
    have step (i : ℕ) (r : R) : ι i r = ι (i + 1) (r * a i) := by
      have eq := Module.DirectLimit.of_f (G := fun _ : ℕ => R) (f := tr a) (hij := Nat.le_succ i) (x := r)
      change ι (i + 1) (tr a i (i + 1) (Nat.le_succ i) r) = ι i r at eq
      rw [tk a (Nat.le_refl i), ts] at eq; exact eq.symm
    have gen (i : ℕ) : ι i 1 ∈ smulSubmodule (jacobsonRadical R) D :=
      Submodule.subset_span ⟨a i, ha i, ι (i + 1) 1, by rw [step i 1, one_mul, ← map_smul, smul_eq_mul, mul_one]⟩
    have full : smulSubmodule (jacobsonRadical R) D = ⊤ := top_unique fun x _ => by
      obtain ⟨i, r, hr⟩ := Module.DirectLimit.exists_of x
      change ι i r = x at hr; rw [← hr]
      simpa only [← map_smul, smul_eq_mul, mul_one] using (smulSubmodule (jacobsonRadical R) D).smul_mem r (gen i)
    have : Subsingleton D := h D full
    obtain ⟨j, hj, he⟩ := Module.DirectLimit.of.zero_exact (Subsingleton.elim (ι 0 (1 : R)) 0)
    have tfz : ∀ (k : ℕ) (hk : 0 ≤ k), tr a 0 k hk 1 = seqProd a k := fun k => by
      induction k with | zero => exact fun _ => ts a 0 1 | succ k ih => exact fun hk => by rw [show tr a 0 (k + 1) hk 1 = tr a 0 k (Nat.zero_le k) 1 * a k from tk a (Nat.zero_le k) 1, seqProd, ih (Nat.zero_le k)]
    exact ⟨j, (tfz j hj).symm.trans he⟩
