# How should jumping around memory be priced?

This page compares the options for open question 1, including
@ottojung's vector proposal (option G). Everything here is
analysis and proposal by Claude, not a decision. The cost estimates are
rough, worked out by hand, and should be checked against the prototype.

## The question in plain words

Today the machine's registers can only add 1, subtract 1, copy and
compare. A register is how a program says which memory cell it wants, so
to reach cell 1,000,000 a program first has to count up to 1,000,000.
Moving a long way through memory costs as many steps as the distance,
just as on a tape.

Programs that read memory in order do not notice. Programs that jump
around do:

- **Binary search** in a sorted list of a million numbers jumps half
  the list, then a quarter, and so on. On a normal computer that is 20
  steps. Here it costs about a million, because the jumps add up to the
  length of the list.
- **A hash table** jumps straight to a computed slot. Here each lookup
  costs about the size of the table.
- **Graph search** follows edges to arbitrary nodes. Here each edge
  costs about the number of nodes.

So under the current rules, the machine rewards algorithms that stream
through memory and punishes almost everything built on arrays,
pointers and indexes.

## The options

Each option says what changes, what it does to standard algorithms, and
whether it opens a way to do lots of work in one step. That last point
matters because the design forbids free bulk work.

### A. Keep the machine as it is

**What changes:** nothing.

**Effect:** reading in order is cheap, and every jump costs its
distance. The machine behaves like a Turing machine with several heads.
Merge sort is fine, because its passes stream. Binary search, hashing,
heaps, union-find and graph search lose most or all of their advantage.

**Free bulk work:** none. This is what the current register rules were
designed to prevent.

**Fit with the intents:** perfect, since nothing changes. The README
should then say plainly that random access costs distance.

### B. Move bits between registers and memory, one bit per step

**What changes:** two new instructions. One reads a memory bit into a
register by doubling the register and adding the bit. The other writes a
register's lowest bit to memory and halves the register. Each costs one
step, like every other instruction.

**Effect:** a program can turn an address stored as binary in memory
into a register in one step per bit. Reaching cell 1,000,000, a 20-bit
number, takes about 20 steps instead of a million. Standard algorithms
keep their usual speed up to a small extra factor for handling numbers
bit by bit.

**Free bulk work:** registers can now hold long numbers, and comparing
or copying two of them still costs one step. A program could pack a
long string into a register and compare it with another in one step. But
packing costs one step per bit, and a program has only a fixed number of
registers, so it can hold only a few packed values at once. As far as I
can see, this saves at most a constant factor of about the number of
registers. That argument should be checked carefully before this option
is adopted.

**Fit with the intents:** the score is still a plain count of
instructions. Turning binary data into a number is still not free,
because it costs one step per bit. The README's observation that no value
exceeds V + t after t steps changes to a register holding at most about
t more bits after t steps. Memory addresses can then grow much faster
than time, which is harmless while memory is not scored (open question 4).

### C. Charge every step by how long its numbers are

**What changes:** the same instructions as B, but each step costs the
number of binary digits in the numbers it touches. This is the classic
"logarithmic cost" machine (Cook and Reckhow, 1973).

**Effect:** no step is ever cheap on a long number, so free bulk work is
impossible by construction. The price is an extra factor of about log n
on everything, even simple counting: adding 1 to a counter that counts
to a million costs 20.

**Free bulk work:** none.

**Fit with the intents:** the score stops being a plain count of
instructions and becomes a count of bit operations. That changes the
"one cost model" record.

### D. Word machine, the textbook model

**What changes:** memory holds words of about log n bits, where n is the
size of the input, and adding, subtracting, shifting and comparing words
each cost one step. This is the model most algorithms textbooks use.

**Effect:** every standard algorithm has exactly its textbook cost.

**Free bulk work:** a step works on a whole word at once. Known tricks
use that to sort faster than n log n (Andersson, Hagerup, Nilsson and
Raman, 1995). Textbooks accept this, but it is work done many bits at a
time.

**Fit with the intents:** poor. It replaces one-bit memory and the
add-1-or-subtract-1 registers, and the word size would have to change
with each input's size, which is awkward under a distribution over
inputs of every size.

### E. One-step arithmetic on numbers of any size

**What changes:** registers hold numbers of any size, and adding and
multiplying them costs one step.

**Why not:** multiplying a number by itself doubles its length, so after
a few dozen steps a register holds more bits than there are atoms in the
universe. Hartmanis and Simon (1974) showed that such a machine solves
very hard problems in absurdly few steps. It is listed only so that
nobody proposes it again.

### F. Pointer machine

**What changes:** memory is a web of nodes linked by pointers, and
following a pointer costs one step.

**Why not:** it has no arrays and no bit memory, so it fits neither the
intents nor problems whose inputs are strings of bits.

### G. Vectors instead of raw memory (proposed by @ottojung)

**What changes:** programs no longer address one big memory. Instead
they create vectors, as in Scheme:

- `make-vector n` makes a vector of n cells, all set to 0;
- `vector-ref v i` reads cell i;
- `vector-set! v i x` writes cell i;
- `vector-length v` gives n.

Creating a vector is expensive, for example 1 + n² steps. Reading or
writing a cell is then one step.

**The key point: what a cell may hold.** Reading memory is already one
step today, once the address is in a register. What is slow is getting
the address there: memory holds single bits, and a register can only
count, so turning bits back into a number like 1,000,000 means counting
to it. Vectors fix this only if a cell can hold a whole number, or a
reference to another vector. Then a program can store "my neighbour is
node 734,021" in a cell and get that number back in one step. If cells
hold only bits, vectors change nothing.

With cells that hold numbers, the add-1-or-subtract-1 rule still keeps
every number at most V + t after t steps. So a cell holds at most about
log t bits, a little like a textbook word, and there is no new
operation that could do many bits of work at once.

**A worked example.** Take a graph where node 5 has node 734,021 as a
neighbour.

- **Cells hold bits:** the neighbour is stored as its 20 binary digits.
  To look at node 734,021, the program needs the number 734,021 in a
  register to use as an index. Registers can only count, so it counts to
  734,021: about 734,000 steps for one edge.
- **Cells hold numbers:** `vector-ref` puts 734,021 straight into a
  register. One step for one edge.
- **Cells hold bits or references to vectors:** the neighbour is stored
  as a reference to node 734,021's own vector, so no number is ever
  needed. Following an edge is one step. This keeps memory free of whole
  numbers. The cost moves to anything that turns bits into a position:
  finding a node from its 20-bit name in the input means walking a
  20-level tree, about 20 steps, and hash tables become such trees too.

**Conversions between numbers and bit vectors (asked by @ottojung).**
Take the bits-or-references cells and add two operations: turn a vector
of b bits into the number it spells, and turn a number into the vector of
its b bits. Each costs about b steps, one per binary digit. "Linear"
has to mean linear in the number of digits. Linear in the number's value
would just be counting, which programs can already do.

- **The neighbour example:** node 734,021's name is 20 bits in the input.
  Converting it costs about 20 steps, and `vector-ref` on the node table
  is one more. Reading those 20 bits costs 20 steps anyway, so this is
  no slower than reading the input. After that, the program can store a
  reference to the node and follow it in one step every later time.
- **Is it safe?** Registers can now hold long numbers, and comparing or
  copying two of them is still one step. A long number costs one step per
  digit to make, though, and with cells holding only bits or references,
  long numbers can live only in the few registers a program has. As with
  option B, that saves at most a constant factor.
- **The one combination to avoid:** conversions together with cells that
  hold whole numbers. Then a program could turn each of a million long
  strings into a number, store them all in cells, and compare any two in
  one step. That is real free bulk work, not a constant factor. So it is
  either number cells without conversions, where numbers stay small
  because they can only be counted to, or bits-or-references cells with
  conversions.
- **One direction or both?** Bits to number is the one that fixes random
  access. Number to bits is needed whenever a program must write a
  number out, for example a count in its answer or the input to a hash.
  Without it, writing out the digits of a number costs about its value.
  Neither direction opens anything the other closes, so both are safe.

**Bits only, with conversions (proposed by @ottojung).** Cells hold only
bits, with no references. `make-vector n` costs 1 + 2n, and so does each
conversion between a number and n bits.

- **Pointers become stored numbers.** Without references, a program
  keeps its vectors only in its few registers, so in practice it works in
  a handful of big bit vectors. A graph is laid out inside one of them,
  and "my neighbour is node 734,021" is stored as 20 bits. Following that
  edge means converting the 20 bits, about 41 steps, and then one
  `vector-ref`.
- **What that costs.** Graph search reads each edge once, and the input
  already spends about 20 steps per edge just being read, so the search
  costs about as much as reading the graph. The difference shows up when
  the same pointers are followed many times. A million lookups in a
  search tree of depth 20 take about 2 × 10⁷ steps with references and
  about 8 × 10⁸ without them, a factor of roughly 40, which grows like
  log n.
- **Conversions should take a slice.** Converting "20 bits starting at
  position k" for 1 + 2 × 20 steps avoids first copying those 20 bits
  into a small vector of their own. Without slices, every hop also pays
  for a fresh small vector and the copy.
- **Is it safe?** Yes. Long numbers can live only in registers, so the
  one-step comparison of long numbers saves at most a constant factor,
  as in option B. A conversion costs as much as making the bits, and
  every price grows linearly with the number of bits.
- **Fit with the intents:** best of the vector variants. Memory still
  holds only bits, as the one-bit-memory record says. Vectors and
  conversions replace raw addresses and the hidden counting.

In effect this is option B packaged as Scheme vectors, with an honest
price for every step.

**Effect, with numbers in cells:** a graph stored as vectors of
neighbour numbers is searched in about edges + nodes steps, exactly the
textbook cost. A hash table lookup is one step once the hash is known.
Binary search costs about 20 steps if the sorted data is stored as a
tree of vectors, or with a table of doubled numbers that takes about n
steps to build once.

**The creation charge: n² or n?** A quadratic charge can be dodged by
nesting small vectors. For a million cells:

| Layout | Cost to create | Steps per access |
|---|---|---|
| One flat vector, n² charge | about 10¹² | 1 |
| 1,000 vectors of 1,000, n² charge | about 10⁹ | 2 |
| 100 × 100 × 100, n² charge | about 10⁸ | 3 |
| Binary tree of 2-cell vectors, n² charge | about 5 × 10⁶ | about 20 |
| One flat vector, n charge | about 10⁶ | 1 |

So under an n² charge, the cheapest way to hold a million numbers is a
tree with about 20 steps per access. That is roughly where option B ends
up, reached in a more roundabout way. Flat arrays, the thing vectors are
meant to make cheap, become the most expensive choice. Merge sort, which
needs an array as long as its input, would pay about n² just to start.

A charge of about n steps is what filling n cells with zeros costs. It
is also nearly forced already: to ask for a vector of size n, the
program first needs n in a register, and counting to n costs about n
steps.

Any charge of the form a + b·n works the same way, for example
@ottojung's 1 + 2n. Nesting never pays under such a charge, because the
total number of cells is the same and every extra vector adds its own
fixed part. The exact constants only shift how much a program saves by
reusing a vector instead of making a new one.

**Loopholes checked:**

- **Reusing one huge vector:** it is paid for once per run, inside the
  run, so nothing is carried between inputs.
- **Nesting to dodge the charge:** works against an n² charge, as the
  table shows. It gains nothing against an n charge.
- **Copying:** copying a vector reference is one step but shares the
  same cells. There is no one-step copy of a whole vector.
- **Big numbers in cells:** cells only hold numbers the program could
  count to, so they stay small.

**Fit with the intents:** this replaces one-bit memory and changes the
rule that memory is not an array of whole numbers. In spirit the rule
survives, because the numbers stay small. It fits the Scheme-like
language naturally, since Scheme already has exactly these vector
operations. The problem's input would be given as vectors too.

**What stays slow:** arithmetic. Comparing, adding or halving two
numbers still means counting, under every option that keeps the
add-1-or-subtract-1 rule. Tables built inside the run are the
workaround. Adding a one-step "is x less than y" would be safe, because
it creates no new numbers. That is a separate decision.

## Side by side

Rough costs for n numbers of about log n bits each. "Edges" means the
number of edges in a graph with n nodes.

| | A: as is | B: bits in, bits out | C: cost by length | D: word machine | G: vectors, n charge |
|---|---|---|---|---|---|
| Read the input once | ~ n log n | ~ n log n | ~ n log² n | ~ n | ~ n |
| Merge sort | ~ n log² n | ~ n log² n | ~ n log³ n | ~ n log n | ~ n log n, if "less than" is one step |
| Binary search | ~ n | ~ log² n | ~ log³ n | ~ log n | ~ log n, data stored as a tree |
| Hash table lookup | ~ n | ~ log n | ~ log² n | ~ 1 | ~ 1 after hashing |
| Graph search | ~ edges × n | ~ edges × log n | ~ edges × log² n | ~ edges + n | ~ edges + n |
| Free bulk work | none | small, at most a constant factor | none | whole words at a time | none found |
| Changes to the intents | none | two instructions added | cost becomes bit operations | machine replaced | vectors replace bit memory |

## Suggested pick: G with bits only, as @ottojung proposed

Vectors of bits, `make-vector n` at 1 + 2n, and conversions between a
number and n bits at 1 + 2n, working on a slice of a vector. It keeps
memory made of bits, gives every step an honest price, and opens no free
bulk work. Following a stored pointer costs about 2 steps per bit of the
pointer instead of one step. References in cells would remove that log n
factor for pointer-heavy work, and can be added later if a problem needs
them.

This replaces my earlier picks. Other safe alternatives are number cells
without conversions, and bits-or-references cells with conversions.
Mixing number cells with conversions is not safe.

If vectors are not wanted, B is the smallest change that fixes random
access. If the tape-like behaviour is what you want, A is consistent, and
nothing needs to change except saying so plainly in the README.
