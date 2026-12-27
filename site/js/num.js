// Exact arithmetic on the ledger's numbers. A number is written "a" or "a/b"
// and can be far too large, or too close to another one, for floating point.

export function rat(s) {
  const [n, d] = String(s).split("/");
  return { n: BigInt(n), d: d ? BigInt(d) : 1n };
}

// The same fraction in lowest terms.
export function lowest(s) {
  const { n, d } = rat(s);
  let [a, b] = [n < 0n ? -n : n, d];
  while (b) [a, b] = [b, a % b];
  return { n: n / a, d: d / a };
}

export function cmp(a, b) {
  const x = rat(a), y = rat(b), l = x.n * y.d, r = y.n * x.d;
  return l < r ? -1 : l > r ? 1 : 0;
}

export function sub(a, b) {
  const x = rat(a), y = rat(b);
  return `${x.n * y.d - y.n * x.d}/${x.d * y.d}`;
}

// a / b as a floating-point number, for drawing.
// A place in a drawing, in percent. Browsers differ in the last digits of a number, which are far
// below what can be seen, so these are left out and a page is the same wherever it is drawn.
export const spot = (x) => Number(x.toFixed(3));

export function ratio(a, b) {
  const x = rat(a), y = rat(b), den = x.d * y.n;
  return den === 0n ? 0 : Number((x.n * y.d * 10n ** 12n) / den) / 1e12;
}

const group = (s) => s.replace(/\B(?=(\d{3})+(?!\d))/g, ",");
const sup = (e) => String(e).replace(/./g, (c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]));

// n/d rounded half up to k decimals, without trailing zeros.
function fixed(n, d, k) {
  const p = 10n ** BigInt(k);
  const q = String((2n * n * p + d) / (2n * d)).padStart(k + 1, "0");
  const frac = k ? q.slice(-k).replace(/0+$/, "") : "";
  return group(k ? q.slice(0, -k) : q) + (frac ? "." + frac : "");
}

// The power of ten of n/d's leading digit.
function exponent(n, d) {
  let e = String(n).length - String(d).length;
  const below = e >= 0 ? n < d * 10n ** BigInt(e) : n * 10n ** BigInt(-e) < d;
  return below ? e - 1 : e;
}

// { text, exact }: a short form to read, and whether it is the exact value.
export function short(s) {
  const { n, d } = rat(s);
  if (n < 0n) { const r = short(`${-n}/${d}`); return { text: "−" + r.text, exact: r.exact }; }
  if (n === 0n) return { text: "0", exact: true };
  const e = exponent(n, d);
  if (e >= 10 || e < -4) {
    const shift = 10n ** BigInt(Math.abs(e));
    const [a, b] = e >= 0 ? [n, d * shift] : [n * shift, d];
    return { text: `${fixed(a, b, 2)} × 10${sup(e)}`, exact: (a * 100n) % b === 0n };
  }
  if (n % d === 0n) return { text: group(String(n / d)), exact: true };
  if ((n * 10000n) % d === 0n) return { text: fixed(n, d, 4), exact: true };
  const k = e >= 3 ? 1 : e >= 1 ? 2 : e >= 0 ? 3 : 3 - e;
  return { text: fixed(n, d, k), exact: false };
}

export const plain = (s) => { const r = short(s); return (r.exact ? "" : "about ") + r.text; };

// How much lower a record got, in percent of what it was: "49.7%". A cut is never
// rounded to nothing, and never to all of the record unless it was all of it.
export function percent(before, after) {
  const x = rat(sub(before, after)), y = rat(before);
  const n = 100n * x.n * y.d, d = x.d * y.n, gap = 100n * d - n;
  if (n <= 0n) return "0%";
  if (gap <= 0n) return "100%";
  if (n * 100n < d) return "under 0.01%";
  if (gap * 10n > d) return `${fixed(n, d, n < d ? 2 : 1)}%`;
  const k = [1, 2, 3, 4].find((i) => gap * 10n ** BigInt(i) >= d);
  if (!k) return "over 99.9999%";
  const p = 10n ** BigInt(k);
  return `${fixed((n * p) / d, p, k)}%`;
}

// "point" for exactly 1, "points" for every other amount.
export const pointWord = (s) => (plain(s) === "1" ? "point" : "points");

// HTML: rounded values carry the exact one as a title.
export function num(s) {
  const r = short(s);
  return r.exact ? r.text : `<span class="approx" title="Exactly ${String(s)}"><i>≈</i>${r.text}</span>`;
}

// Round axis steps: 1, 2 or 5 times a power of ten, at least max/want apart.
export function niceStep(max, want) {
  const raw = max / want, p = 10 ** Math.floor(Math.log10(raw));
  return [1, 2, 5, 10].map((m) => m * p).find((s) => s >= raw * 0.999);
}

export function axisLabel(v) {
  if (v !== 0 && (Math.abs(v) >= 1e10 || Math.abs(v) < 1e-4)) {
    const e = Math.floor(Math.log10(Math.abs(v)));
    return `${Number((v / 10 ** e).toPrecision(3))} × 10${sup(e)}`;
  }
  // Marks on a scale are round numbers, so the short form loses nothing.
  for (const [size, letter] of [[1e9, "B"], [1e6, "M"]]) {
    if (Math.abs(v) >= size) return `${group(String(Number((v / size).toPrecision(6))))}${letter}`;
  }
  return group(String(Number(v.toPrecision(10))).split(".")[0]) +
    (Number.isInteger(v) ? "" : "." + (String(Number(v.toPrecision(10))).split(".")[1] || "0"));
}
