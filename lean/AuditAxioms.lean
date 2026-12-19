import BajnokShahriari

open BajnokShahriari

#print axioms binom_zero_right
#print axioms binom_zero_left_succ
#print axioms binom_succ_succ
#print axioms binom_eq_zero_of_lt
#print axioms binom_self
#print axioms binom_one_right
#print axioms binom_mono_left_succ
#print axioms binom_mono_left
#print axioms binom_pos
#print axioms binom_symm
#print axioms binom_absorb_step
#print axioms binom_ratio
#print axioms delta_pascal
#print axioms sumRange_congr
#print axioms binom_diff_telescope
#print axioms binom_diff_eq_sum
#print axioms evalKKR_append
#print axioms shadowKKR_append
#print axioms evalKKR_lt_binom
#print axioms kkr_unique
#print axioms kkr_concat
#print axioms runKKR_valid
#print axioms runKKR_eval
#print axioms runKKR_shadow
#print axioms kkr_lym
#print axioms expandOne_length
#print axioms expandList_length_ge
#print axioms pairStep_length_doubly_exp
#print axioms expandOne_mem_lt
#print axioms expandList_mem_lt
#print axioms pairStep_offsets_lt_D
#print axioms sumOffsets_append
#print axioms sumOffsets_expandOne
#print axioms pairStep_sum_conservation
#print axioms iterPair_D_telescope
#print axioms offset_identity
#print axioms expandOne_shift
#print axioms expandList_shift
#print axioms pairStep_shiftState
#print axioms pairing_s0_eq_shift_s1
#print axioms pairing_s0_T_eq_s1_T
#print axioms pairing_s0_D_eq_s1_D_succ
#print axioms part2_from_part1

def main : IO Unit :=
  IO.println "AuditAxioms complete."
