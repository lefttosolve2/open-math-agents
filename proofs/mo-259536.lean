import OMAStatements.S_mo_259536
import Mathlib
open OMA.S_mo_259536
private def valW {A I : Type*} [Ring A] (g : I → A) (l : List I) := (l.map g).prod
private def degW {I : Type*} (w : I → Fin 2) (l : List I) := (l.map (fun i => (w i : ℕ))).sum
private theorem memW {A k I : Type*} [Field k] [Ring A] [Algebra k A] (G : ℕ → Submodule k A) [GradedAlgebra G] (w : I → Fin 2) (g : I → A) (hg : ∀ i, g i ∈ G (w i)) (l : List I) : valW g l ∈ G (degW w l) := by
  induction l with
  | nil => exact SetLike.one_mem_graded _
  | cons i l ih => exact SetLike.mul_mem_graded (hg i) ih
private theorem shortW {A k : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] (G : ℕ → Submodule k A) [GradedAlgebra G] {m : ℕ} (w : Fin m → Fin 2) (g : Fin m → A) (hg : ∀ i, g i ∈ G (w i)) (hc : ∀ i j (x y : A), x ∈ G i → y ∈ G j → x*y = (-1:k)^(i*j) • (y*x)) (l : List (Fin m)) (hne : valW g l ≠ 0) : degW w l ≤ m := by
  let odd := fun i => w i == 1
  have aux (t : List (Fin m)) (ht : valW g t ≠ 0) : (t.filter odd).Nodup := by
    induction t with
    | nil => simp
    | cons i t ih =>
      have htail : valW g t ≠ 0 := by intro hz; apply ht; change g i * valW g t = 0; rw [hz, mul_zero]
      by_cases hi : odd i = true
      · simp only [List.filter_cons_of_pos hi, List.nodup_cons]
        refine ⟨?_, ih htail⟩
        intro h
        obtain ⟨a,b,rfl⟩ := List.append_of_mem (List.mem_filter.mp h).1
        have wi : w i = 1 := by simpa [odd] using hi
        have hh := hc _ _ _ _ (hg i) (hg i)
        have sq : g i * g i = 0 := by
          rw [wi] at hh
          norm_num at hh
          have hz : (2:k) • (g i * g i) = 0 := by rw [show (2:k) = 1+1 by norm_num, add_smul, one_smul]; exact eq_neg_iff_add_eq_zero.mp hh
          exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
        have swap := hc _ _ _ _ (hg i) (memW G w g hg a)
        apply ht
        simp only [valW, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
        change g i * (valW g a * (g i * valW g b)) = 0
        rw [← mul_assoc, swap, smul_mul_assoc, mul_assoc, ← mul_assoc (g i), sq, zero_mul, mul_zero, smul_zero]
      · simpa [List.filter_cons, hi] using ih htail
  have eqn (t : List (Fin m)) : degW w t = (t.filter odd).length := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      change (w i : ℕ) + degW w t = _
      rw [ih, List.filter_cons]
      have h : w i = 0 ∨ w i = 1 := by have := (w i).isLt; omega
      rcases h with h|h <;> simp [odd,h,Nat.add_comm]
  rw [eqn]; simpa using (aux l hne).length_le_card

private theorem spans {k A I : Type*} [Field k] [Ring A] [Algebra k A] (g : I → A) (hs : Function.Surjective (FreeAlgebra.lift k g)) (x : A) : x ∈ Submodule.span k (Set.range (valW g)) := by
  let S := Submodule.span k (Set.range (valW g))
  have vm (l) : valW g l ∈ S := Submodule.subset_span ⟨l,rfl⟩
  have prod {x y : A} (hx : x ∈ S) (hy : y ∈ S) : x*y ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨v,rfl⟩ := hy; simpa [valW] using vm (u++v)
      | zero => simp
      | add _ _ _ _ h j => simpa [mul_add] using S.add_mem h j
      | smul r y _ h => simpa [mul_smul_comm] using S.smul_mem r h
    | zero => simp
    | add _ _ _ _ h j => simpa [add_mul] using S.add_mem h j
    | smul r y _ h => simpa [smul_mul_assoc] using S.smul_mem r h
  obtain ⟨a,rfl⟩ := hs x
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa [valW, Algebra.smul_def] using S.smul_mem r (vm [])
  | grade1 i => simpa [valW] using vm [i]
  | add a b ha hb => simpa using S.add_mem ha hb
  | mul a b ha hb => simpa using prod ha hb

theorem OMA.solution : type_of% @OMA.S_mo_259536.main := by
  classical
  intro k A _ _ _ _ G _ _ P hc d _ _ _ _
  let g := P.generator
  have vanish (n : ℕ) (hn : P.size < n) (x : A) : ((DirectSum.decompose G x) n : A) = 0 := by
    induction spans g P.surjective x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l,rfl⟩ := hy
      by_cases hz : valW g l = 0
      · simp [hz]
      exact DirectSum.decompose_of_mem_ne G (memW G P.weight g P.homogeneous l) (by have := shortW G P.weight g P.homogeneous hc l hz; omega)
    | zero => simp
    | add _ _ _ _ h j => simp_all
    | smul r y _ h =>
      rw [DirectSum.decompose_smul]
      change r • (((DirectSum.decompose G y) n) : A) = 0
      rw [h, smul_zero]
  let f := hilbertSeries G d
  refine ⟨PowerSeries.trunc (P.size+1) f, 1, by simp, ?_⟩
  simp only [Polynomial.coe_one, mul_one]
  ext n
  by_cases hn : n < P.size+1
  · simp [PowerSeries.coeff_trunc, hn,f]
  · have hz (x : cycles G d n) : x = 0 := by
      apply Subtype.ext
      rw [← DirectSum.decompose_of_mem_same G x.property.1]
      exact vanish n (by omega) x
    have : Subsingleton (cycles G d n) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    have : Subsingleton (homology G d n) := (Submodule.Quotient.mk_surjective _).subsingleton
    simp [PowerSeries.coeff_trunc, hn, f, hilbertSeries, Module.finrank_zero_of_subsingleton]
