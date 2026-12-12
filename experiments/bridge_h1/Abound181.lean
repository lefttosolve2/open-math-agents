import Row6Main
import Row6CompactCut0021

namespace Row6

theorem abound_181_2 : P2.ABound 181 2 39 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut181.cut_21 Row6GeneratedCut181.full_run_ok

#print axioms abound_181_2

end Row6
