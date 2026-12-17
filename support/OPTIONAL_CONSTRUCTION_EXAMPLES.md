# Two optional construction examples

These examples illustrate, but are not used to prove, the manuscript's scope
restriction and general four-edge replacement. The executable independent
checks are in [the revision replay](../review/replay_independent_revision.py).

## A five-vertex scope counterexample

On A–B–C–D–T, let (x,y,z) be a uniform permutation and let K be an
independent fair bit. The wide-zero core reports (x,x,y,y) in secret zero
and (x,z,z,y) in secret one. Replace D by (y,K) and set
T = (K XOR s, C−x mod 3). The capacities are (3,3,3,6,4).
The core edges retain recovery; DT recovers by XOR. In ACT the residue
is a function of the common uniform distinct pair (x,C). In BT, B is
uniform for either fixed nonzero residue. AD and BD add only an independent
fair bit to standard inside reports. These are all maximal independent views.

If the right missing color is added to T, it is the third color outside
(x,C). With the residue it recovers the ordered pair (x,C). The enlarged
view at B and T then recovers the bit: B=x exactly in secret zero. The
replay verifies the original joint secrecy and disjoint supports of the
enlarged view. This does not contradict privacy for the projected core.

## A four-edge substitution with 48 tapes

Use capacities (2,6,3,3,6,4,3,4,2), with one core at vertices 2–5. The
exterior edge 1–2 and the four-edge tail originally cost four bits in
addition to a core phase, for 96 tapes. Pair edges 1–2 and 5–6 by the
carrier construction, put a star at vertex 7 covering 6–7 and 7–8, and
retain an independent pad on 8–9. The actual widths are
(2,6,3,3,6,4,2,4,2). The core phase and three bits give 48 tapes, within
the required bound U(9)=72. No individual optimality is claimed.
