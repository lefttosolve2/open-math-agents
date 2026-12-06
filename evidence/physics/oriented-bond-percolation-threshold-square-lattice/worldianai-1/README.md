# Oriented bond percolation on the square lattice

This certificate uses Olivier Couronné's [Update on lower bounds for
oriented percolation](https://arxiv.org/abs/2308.11259), Sections 2.1–2.4.
It uses every length-17 occupancy word with first bit occupied, whereas
the paper's reported bond bound 0.636893 used a truncated set of words.
The coupling of Section 2.3 bounds the probability of survival to level
n by the expected generation-n population of this multitype branching
process. Thus a mean offspring matrix M with spectral radius less than
one proves extinction.

Write the parent word as x_0,...,x_16, with x_0=1 and x_17=0.
For successor j=1,...,17 its occupancy probability is
r_j=1-(1-p)^(x_(j-1)+x_j). Occupancy events at distinct successors use
disjoint bonds and are independent. The up child has probability p,
followed by successor bits 1 through 16. The right child has probability
p(1-p*x_1), followed by successor bits 2 through 17. Its first bit
requires the rightward bond to be open and any competing upward bond
to be closed. The two child events may be dependent on each other.
Linearity of expectation suffices for the mean matrix.

For each child expectation, the program sums out the final successor
bit first. Each step retains the adjacent parent bit needed by the next
factor. The shape of the intermediate array represents a prefix of
successor bits, that adjacent parent bit, and a suffix of parent bits.
This gives O(k 2^k) work and O(2^k) memory for a width-k application
rather than storing the mean matrix.

Floating-point power iterations only propose a positive integer witness
v, checked to lie between 1 and 10^8. For p=6369/10000 all Bernoulli
probabilities are represented with denominator 10^8. Each weighted sum
in the verification is rounded up in integer arithmetic, and each
result remains at most 10^8. All intermediates are bounded by 2*10^16+10^8,
below the signed 64-bit limit. The final strict cross-multiplied
comparison proves Mv < v in every state. Hence the spectral radius is
at most max_i (Mv)_i/v_i < 1 and the critical probability is at least
0.6369. The upper endpoint 2/3 is the literature bound cited by the
problem brief.
