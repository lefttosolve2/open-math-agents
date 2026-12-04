import OMAStatements.S_mo_222862
import Mathlib

/-!
The real power is continuous at every pair with positive base. This gives the right limit, and
the left limit because the left limit of the positive monotone function `f` is at least
`f (t - 1) > 0`. The derivative is the usual formula for `f ^ M` with positive base.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hpos hmono _ t hf hM g
  refine ⟨hf.rpow hM (Or.inl (hpos t).ne'), ?_, ?_⟩
  · intro fLeft mLeft hfl hMl
    have hfl0 : 0 < fLeft := by
      have h1 : ∀ᶠ s in nhdsWithin t (Set.Iio t), f (t - 1) ≤ f s := by
        have h2 : Set.Ioo (t - 1) t ∈ nhdsWithin t (Set.Iio t) :=
          Ioo_mem_nhdsLT (sub_one_lt t)
        filter_upwards [h2] with s hs
        exact hmono hs.1.le
      exact lt_of_lt_of_le (hpos (t - 1)) (ge_of_tendsto hfl h1)
    exact tendsto_const_nhds.sub (hfl.rpow hMl (Or.inl hfl0.ne'))
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hpos t)
