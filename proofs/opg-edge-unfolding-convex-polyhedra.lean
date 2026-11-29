import OMAStatements.S_opg_edge_unfolding_convex_polyhedra
import Mathlib

open OMA.S_opg_edge_unfolding_convex_polyhedra in
theorem OMA.solution : type_of% @OMA.S_opg_edge_unfolding_convex_polyhedra.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u v s t
    fin_cases i
    · show ((u) - (s)) ^ 2 + ((v) - (t)) ^ 2 + ((0) - (0)) ^ 2 = ((u) - (s)) ^ 2 + ((v) - (t)) ^ 2
      ring
    · show ((0) - (0)) ^ 2 + ((v) - (t)) ^ 2 + ((u) - (s)) ^ 2 = ((-u) - (-s)) ^ 2 + ((v) - (t)) ^ 2
      ring
    · show ((1) - (1)) ^ 2 + ((v) - (t)) ^ 2 + ((u) - (s)) ^ 2 = ((1+u) - (1+s)) ^ 2 + ((v) - (t)) ^ 2
      ring
    · show ((u) - (s)) ^ 2 + ((0) - (0)) ^ 2 + ((v) - (t)) ^ 2 = ((u) - (s)) ^ 2 + ((-v) - (-t)) ^ 2
      ring
    · show ((u) - (s)) ^ 2 + ((1) - (1)) ^ 2 + ((v) - (t)) ^ 2 = ((u) - (s)) ^ 2 + ((1+v) - (1+t)) ^ 2
      ring
    · show ((u) - (s)) ^ 2 + ((1-v) - (1-t)) ^ 2 + ((1) - (1)) ^ 2 = ((u) - (s)) ^ 2 + ((2+v) - (2+t)) ^ 2
      ring
  · intro t
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show ((0 : ℝ), (t : ℝ), (0 : ℝ)) = ((0 : ℝ), (t : ℝ), (0 : ℝ))
      norm_num
    · show ((0 : ℝ), (t : ℝ)) = ((-0 : ℝ), (t : ℝ))
      norm_num
    · show ((1 : ℝ), (t : ℝ), (0 : ℝ)) = ((1 : ℝ), (t : ℝ), (0 : ℝ))
      norm_num
    · show ((1 : ℝ), (t : ℝ)) = ((1+0 : ℝ), (t : ℝ))
      norm_num
    · show ((t : ℝ), (0 : ℝ), (0 : ℝ)) = ((t : ℝ), (0 : ℝ), (0 : ℝ))
      norm_num
    · show ((t : ℝ), (0 : ℝ)) = ((t : ℝ), (-0 : ℝ))
      norm_num
    · show ((t : ℝ), (1 : ℝ), (0 : ℝ)) = ((t : ℝ), (1 : ℝ), (0 : ℝ))
      norm_num
    · show ((t : ℝ), (1 : ℝ)) = ((t : ℝ), (1+0 : ℝ))
      norm_num
    · show ((t : ℝ), (1 : ℝ), (1 : ℝ)) = ((t : ℝ), (1-0 : ℝ), (1 : ℝ))
      norm_num
    · show ((t : ℝ), (1+1 : ℝ)) = ((t : ℝ), (2+0 : ℝ))
      norm_num
  · intro i j hij u v s t hu hv hs ht h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h1 : (u : ℝ) = -s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = 1+s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = -t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 1+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 2+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (-u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · exact absurd rfl hij
    · have h1 : (-u : ℝ) = 1+s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (-u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = -t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (-u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 1+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (-u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 2+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (1+u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (1+u : ℝ) = -s := congrArg Prod.fst h
      have h2 : (v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · exact absurd rfl hij
    · have h1 : (1+u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = -t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (1+u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 1+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (1+u : ℝ) = s := congrArg Prod.fst h
      have h2 : (v : ℝ) = 2+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (-v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = -s := congrArg Prod.fst h
      have h2 : (-v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = 1+s := congrArg Prod.fst h
      have h2 : (-v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · exact absurd rfl hij
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (-v : ℝ) = 1+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (-v : ℝ) = 2+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (1+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = -s := congrArg Prod.fst h
      have h2 : (1+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = 1+s := congrArg Prod.fst h
      have h2 : (1+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (1+v : ℝ) = -t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · exact absurd rfl hij
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (1+v : ℝ) = 2+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (2+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = -s := congrArg Prod.fst h
      have h2 : (2+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = 1+s := congrArg Prod.fst h
      have h2 : (2+v : ℝ) = t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (2+v : ℝ) = -t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · have h1 : (u : ℝ) = s := congrArg Prod.fst h
      have h2 : (2+v : ℝ) = 1+t := congrArg Prod.snd h
      linarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2, ht.1, ht.2]
    · exact absurd rfl hij
