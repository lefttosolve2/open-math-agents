import OMAReductions.R_oeis_a110673_R1
import Mathlib

-- READY step oeis-a110673.R1.H1 | PR 124309 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a110673
open OMA.S_oeis_a110673
set_option maxHeartbeats 4000000 in
theorem H1 : OMA.R_oeis_a110673_R1.H1 := by
    intro n hn hterm
    obtain ⟨hpos, hsum, hdiff⟩ := hterm
    interval_cases n
    · decide
    · exact (hdiff ⟨5, 3, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨2, 2, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 3, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 5, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 7, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 7, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 11, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 13, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 13, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 17, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 19, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 19, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 23, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 23, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 23, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 29, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 31, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 31, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 31, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 37, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 37, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 41, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 43, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 43, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 47, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 47, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 47, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 53, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 53, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 53, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 59, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 61, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 61, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 61, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 67, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 67, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 71, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 73, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 73, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 73, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 79, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 79, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 83, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 83, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 83, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 89, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 89, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 89, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 79, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 97, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 97, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 101, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 103, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 103, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 107, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 109, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 109, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 113, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 113, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 113, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 109, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 113, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 113, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 109, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 127, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 127, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 131, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 131, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 131, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 137, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 139, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 139, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 139, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 137, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 139, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 149, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 151, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 151, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 151, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 157, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 157, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 157, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 163, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 163, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 167, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 167, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 167, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 173, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 173, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 173, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 179, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 181, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 181, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 181, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 179, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 181, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 191, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 193, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 193, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 197, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 199, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 199, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 199, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 197, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 199, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 199, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 211, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 211, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 211, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨23, 197, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 211, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 211, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 223, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 223, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 227, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 229, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 229, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 233, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 233, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 233, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 239, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 241, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 241, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 241, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 239, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 241, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 251, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 251, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 251, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 257, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 257, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 257, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 263, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 263, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 263, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 269, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 271, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 271, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 271, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 277, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 277, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 281, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 283, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 283, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 283, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 281, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 283, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 293, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 293, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 293, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 283, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 293, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 293, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨31, 277, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 307, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 307, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 311, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 313, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 313, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 313, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 313, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 331, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 331, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 331, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 337, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 337, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 337, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨29, 317, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 337, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 347, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 349, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 349, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 353, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 353, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 353, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 359, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 359, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 359, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 349, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 367, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 367, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 367, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 373, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 373, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 373, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 379, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 379, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 383, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 383, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 383, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 389, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 389, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 389, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 379, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 397, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 397, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 401, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 401, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 401, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 397, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 409, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 409, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 409, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨17, 401, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 409, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 419, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 421, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 421, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 421, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 419, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 421, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 431, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 433, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 433, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 433, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 439, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 439, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 443, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 443, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 443, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 449, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 449, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 449, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨19, 439, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 457, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 457, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 461, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 463, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 463, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 467, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 467, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 467, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 463, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨11, 467, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 467, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 479, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 479, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 479, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨31, 457, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 487, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 487, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨3, 491, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨5, 491, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨7, 491, by norm_num, by norm_num, by norm_num⟩).elim
    · decide
    · exact (hsum ⟨13, 487, by norm_num, by norm_num, by norm_num⟩).elim
end LB5a110673
theorem OMA.solution : OMA.R_oeis_a110673_R1.H1 := LB5a110673.H1
